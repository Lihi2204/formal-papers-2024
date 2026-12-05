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

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2412_11013.PSentences

import Mathlib.Data.Finset.Sigma

/-!
# Partially Commutative Variables and Formal Series

Formalization of partially commutative colored monomials `PCMonomial A` and degree-bounded formal
power series `PCSeries A` for Spencer Daugherty's paper *A Hopf algebra generalization of the
symmetric functions in partially commutative variables* (`arXiv:2412.11013v1`), together with the
actions of index permutations `Equiv.Perm ℕ` and strictly increasing index embeddings `ℕ ↪o ℕ`,
and the uncoloring algebra homomorphism.

## Main declarations

- **Partially commutative monomials**: `PCMonomial`, `PCMonomial.var`, `PCMonomial.wordVar`,
  `PCMonomial.size`, `PCMonomial.toSentence`, `PCMonomial.ofStrictInc`, `PCMonomial.stdMonomial`,
  `PCMonomial.factorPairs`, `PCMonomial.renameMonomial`, `PCMonomial.mapOrderEmb`,
  `PCMonomial.uncolorMonomial`, `PCMonomial.uncolorUnit`, `PCMonomial.uncolorFibers`.
- **Degree-bounded formal power series**: `PCSeries`, `PCSeries.monomial`,
  `PCSeries.toMonomialSeries`, `PCSeries.renameSeries`, `PCSeries.pullbackSeries`,
  `PCSeries.uncolorPCSeries`.

## Source correspondence

- Section 2.4.2: partially commutative variables `x_{a, i}` (`PCMonomial.var`),
  partial commutativity relations (`PCMonomial.var_mul_var_comm`, `PCMonomial.var_mul_var_ne`),
  associated sentences (`PCMonomial.toSentence`), degree-bounded formal series `PCSeries A` with
  noncommutative `Ring` and `Algebra ℚ` structure, quasisymmetric invariance under `ℕ ↪o ℕ`
  (`PCSeries.pullbackSeries_eq_self_iff`), symmetric invariance under `Equiv.Perm ℕ`
  (`PCSeries.renameSeries_eq_self_iff`), and uncoloring (`PCSeries.uncolorPCSeries`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

private lemma list_pmap_eq_map {α β : Type*} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β)
    (l : List α) (hl : ∀ a ∈ l, p a) (hfg : ∀ a ha, f a ha = g a) :
    l.pmap f hl = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.pmap_cons, List.map_cons, hfg, ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)]

private lemma list_map_val_injective {A : Type*} :
    Function.Injective (List.map (NonemptyWord.val : NonemptyWord A → List A)) :=
  List.map_injective_iff.mpr fun _ _ h ↦ NonemptyWord.ext h

private lemma list_perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨⟨Fin.cases 0 (fun i ↦ (e i).succ), Fin.cases 0 (fun i ↦ (e.symm i).succ),
      fun i ↦ by induction i using Fin.cases with | zero => rfl | succ i => simp,
      fun i ↦ by induction i using Fin.cases with | zero => rfl | succ i => simp⟩,
      fun i ↦ by induction i using Fin.cases with | zero => rfl | succ i => exact he i⟩
  | @swap x y l =>
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    refine ⟨Equiv.swap i0 i1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · change y = (x :: y :: l)[(Equiv.swap i0 i1 i0).1]; rw [Equiv.swap_apply_left]; rfl
    · change x = (x :: y :: l)[(Equiv.swap i0 i1 i1).1]; rw [Equiv.swap_apply_right]; rfl
    · have h0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i0 := by simp [i0, Fin.ext_iff]
      have h1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ i1 := by simp [i1, Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩; rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private lemma exists_perm_nat_of_inj :
    ∀ (n : ℕ) (f g : Fin n → ℕ), f.Injective → g.Injective →
      ∃ σ : Equiv.Perm ℕ, ∀ i : Fin n, σ (f i) = g i
  | 0, _, _, _, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | n + 1, f, g, hf, hg => by
    obtain ⟨τ, hτ⟩ := exists_perm_nat_of_inj n (f ∘ Fin.castSucc) (g ∘ Fin.castSucc)
      (hf.comp (Fin.castSucc_injective n)) (hg.comp (Fin.castSucc_injective n))
    let x := τ (f (Fin.last n))
    let y := g (Fin.last n)
    refine ⟨Equiv.swap x y * τ, fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => exact Equiv.swap_apply_left x y
    | cast j =>
      have hj := hτ j; dsimp only [Function.comp_apply] at hj
      have hxj : g j.castSucc ≠ x := fun h ↦
        Fin.castSucc_ne_last j (hf (τ.injective (hj.trans h)))
      have hyj : g j.castSucc ≠ y := fun h ↦ Fin.castSucc_ne_last j (hg h)
      change Equiv.swap x y (τ (f j.castSucc)) = g j.castSucc
      rw [hj, Equiv.swap_apply_of_ne_of_ne hxj hyj]

/-! ### Partially Commutative Monomials -/

section PCMonomials

/-- A monomial in the partially commutative variables `{x_{a, i} | a ∈ A, i ∈ ℕ}`, stored
canonically by its finite support of second indices `support : Finset ℕ` and the nonempty word
`wordAt i` at each `i ∈ support`. -/
@[ext]
structure PCMonomial (A : Type*) where
  /-- The finite set of second indices occurring in the monomial. -/
  support : Finset ℕ
  /-- The word of colors appearing at index `i`. -/
  wordAt : ℕ → List A
  /-- Membership in `support` characterizes non-empty slots `wordAt i ≠ []`. -/
  mem_support_iff : ∀ i, i ∈ support ↔ wordAt i ≠ []

namespace PCMonomial

variable {A B : Type*}

/-- Extensionality for `PCMonomial` in terms of `wordAt` alone. -/
theorem ext_wordAt {m₁ m₂ : PCMonomial A} (h : ∀ i, m₁.wordAt i = m₂.wordAt i) : m₁ = m₂ := by
  apply PCMonomial.ext
  · ext i; simp [m₁.mem_support_iff, m₂.mem_support_iff, h i]
  · exact funext h

theorem ext_wordAt_iff {m₁ m₂ : PCMonomial A} :
    m₁ = m₂ ↔ ∀ i, m₁.wordAt i = m₂.wordAt i := ⟨fun h _ ↦ h ▸ rfl, ext_wordAt⟩

@[simp]
theorem wordAt_eq_nil_iff {m : PCMonomial A} {i : ℕ} : m.wordAt i = [] ↔ i ∉ m.support := by
  rw [m.mem_support_iff, not_not]

theorem wordAt_ne_nil_of_mem {m : PCMonomial A} {i : ℕ} (hi : i ∈ m.support) : m.wordAt i ≠ [] :=
  (m.mem_support_iff i).mp hi

theorem wordAt_eq_nil_of_notMem {m : PCMonomial A} {i : ℕ} (hi : i ∉ m.support) :
    m.wordAt i = [] := wordAt_eq_nil_iff.mpr hi

instance instDecidableEq [DecidableEq A] : DecidableEq (PCMonomial A) := fun m₁ m₂ ↦
  decidable_of_iff (m₁.support = m₂.support ∧ ∀ i ∈ m₁.support, m₁.wordAt i = m₂.wordAt i)
    ⟨fun ⟨hs, hw⟩ ↦ ext_wordAt fun i ↦ by
        by_cases hi : i ∈ m₁.support
        · exact hw i hi
        · rw [wordAt_eq_nil_of_notMem hi, wordAt_eq_nil_of_notMem (hs ▸ hi)],
      fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩⟩

/-- Construct a `PCMonomial` from a finite upper bound `s` on the support of `w`. -/
def ofSupportSubset (s : Finset ℕ) (w : ℕ → List A) (hw : ∀ i, i ∉ s → w i = []) :
    PCMonomial A where
  support := s.filter fun i ↦ 0 < (w i).length
  wordAt := w
  mem_support_iff i := by
    simp only [Finset.mem_filter, List.length_pos_iff_ne_nil]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by_contra fun hi ↦ h (hw i hi), h⟩⟩

@[simp]
theorem wordAt_ofSupportSubset (s : Finset ℕ) (w : ℕ → List A) (hw : ∀ i, i ∉ s → w i = [])
    (i : ℕ) : (ofSupportSubset s w hw).wordAt i = w i := rfl

instance : Monoid (PCMonomial A) where
  one := ⟨∅, fun _ ↦ [], by simp⟩
  mul m₁ m₂ :=
    ⟨m₁.support ∪ m₂.support, fun i ↦ m₁.wordAt i ++ m₂.wordAt i, fun i ↦ by
      simp only [Finset.mem_union, m₁.mem_support_iff, m₂.mem_support_iff, ne_eq,
        List.append_eq_nil_iff, not_and_or]⟩
  mul_assoc _ _ _ := ext_wordAt fun _ ↦ List.append_assoc _ _ _
  one_mul _ := ext_wordAt fun _ ↦ List.nil_append _
  mul_one _ := ext_wordAt fun _ ↦ List.append_nil _

@[simp, grind =] theorem one_support : (1 : PCMonomial A).support = ∅ := rfl
@[simp, grind =] theorem one_wordAt (i : ℕ) : (1 : PCMonomial A).wordAt i = [] := rfl
@[simp, grind =] theorem mul_support (m₁ m₂ : PCMonomial A) :
    (m₁ * m₂).support = m₁.support ∪ m₂.support := rfl
@[simp, grind =] theorem mul_wordAt (m₁ m₂ : PCMonomial A) (i : ℕ) :
    (m₁ * m₂).wordAt i = m₁.wordAt i ++ m₂.wordAt i := rfl

@[simp]
theorem support_eq_empty_iff {m : PCMonomial A} : m.support = ∅ ↔ m = 1 :=
  ⟨fun h ↦ ext_wordAt fun i ↦ by simp [wordAt_eq_nil_iff, h], fun h ↦ h ▸ rfl⟩

/-- The word-monomial `x_{w, i}` placing a nonempty word `w` at second index `i`. -/
def wordVar (w : NonemptyWord A) (i : ℕ) : PCMonomial A where
  support := {i}
  wordAt j := if j = i then w.val else []
  mem_support_iff j := by simp only [Finset.mem_singleton]; split_ifs with h <;> simp [h, w.ne_nil]

/-- The single partially commutative variable `x_{a, i}`. -/
def var (a : A) (i : ℕ) : PCMonomial A := wordVar (NonemptyWord.singleton a) i

@[simp, grind =] theorem support_wordVar (w : NonemptyWord A) (i : ℕ) :
    (wordVar w i).support = {i} := rfl
@[simp, grind =] theorem wordAt_wordVar (w : NonemptyWord A) (i j : ℕ) :
    (wordVar w i).wordAt j = if j = i then w.val else [] := rfl
@[simp, grind =] theorem support_var (a : A) (i : ℕ) : (var a i).support = {i} := rfl
@[simp, grind =] theorem wordAt_var (a : A) (i j : ℕ) :
    (var a i).wordAt j = if j = i then [a] else [] := rfl

theorem wordVar_append (w v : NonemptyWord A) (i : ℕ) :
    wordVar (w ++ v) i = wordVar w i * wordVar v i :=
  ext_wordAt fun j ↦ by simp only [wordAt_wordVar, mul_wordAt]; split_ifs <;> simp

theorem wordVar_mul_wordVar_comm {w v : NonemptyWord A} {i j : ℕ} (hij : i ≠ j) :
    wordVar w i * wordVar v j = wordVar v j * wordVar w i :=
  ext_wordAt fun k ↦ by
    simp only [mul_wordAt, wordAt_wordVar]; split_ifs with h1 h2 h2 <;> simp_all

/-- Variables with distinct second indices commute: `x_{a, i} x_{b, j} = x_{b, j} x_{a, i}`
when `i ≠ j`. -/
theorem var_mul_var_comm {a b : A} {i j : ℕ} (hij : i ≠ j) :
    var a i * var b j = var b j * var a i := wordVar_mul_wordVar_comm hij

/-- Distinct colors at the same second index do not commute:
`x_{a, i} x_{b, i} ≠ x_{b, i} x_{a, i}` when `a ≠ b`. -/
theorem var_mul_var_ne {a b : A} (hab : a ≠ b) (i : ℕ) :
    var a i * var b i ≠ var b i * var a i := fun h ↦ by
  have hw := congrArg (fun m : PCMonomial A ↦ m.wordAt i) h
  simp only [mul_wordAt, wordAt_var, ↓reduceIte] at hw
  exact hab (List.cons.inj hw).1

/-! #### Degree / Size -/

/-- The total degree (number of colored variables) of a monomial `m`. -/
def size (m : PCMonomial A) : ℕ := ∑ i ∈ m.support, (m.wordAt i).length

theorem size_def (m : PCMonomial A) : m.size = ∑ i ∈ m.support, (m.wordAt i).length := rfl

theorem size_eq_sum_of_support_subset {m : PCMonomial A} {s : Finset ℕ} (hs : m.support ⊆ s) :
    m.size = ∑ i ∈ s, (m.wordAt i).length :=
  Finset.sum_subset hs fun _ _ hi ↦ by simp [wordAt_eq_nil_of_notMem hi]

@[simp, grind =] theorem size_one : (1 : PCMonomial A).size = 0 := by simp [size]

@[simp, grind =]
theorem size_mul (m₁ m₂ : PCMonomial A) : (m₁ * m₂).size = m₁.size + m₂.size := by
  rw [size_eq_sum_of_support_subset (Finset.Subset.refl _),
    size_eq_sum_of_support_subset Finset.subset_union_left,
    size_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [List.length_append]

@[simp]
theorem size_eq_zero_iff {m : PCMonomial A} : m.size = 0 ↔ m = 1 := by
  refine ⟨fun h ↦ support_eq_empty_iff.mp (Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_),
    fun h ↦ h ▸ size_one⟩
  rw [size_def, Finset.sum_eq_zero_iff] at h
  have hlen := List.length_pos_of_ne_nil (wordAt_ne_nil_of_mem hi)
  have h0 := h i hi; omega

@[simp, grind =] theorem size_wordVar (w : NonemptyWord A) (i : ℕ) : (wordVar w i).size = w.size :=
  by simp [size, NonemptyWord.size_def]

@[simp, grind =] theorem size_var (a : A) (i : ℕ) : (var a i).size = 1 := by simp [var]

/-! #### Associated Sentences and Canonical Realizations -/

/-- The sentence `I` associated with a monomial `m`, reading the nonempty words `m.wordAt j`
in increasing order of `j ∈ m.support`. -/
def toSentence (m : PCMonomial A) : Sentence A :=
  (m.support.sort (· ≤ ·)).pmap
    (fun j hj ↦ ⟨m.wordAt j, (m.mem_support_iff j).mp ((Finset.mem_sort (· ≤ ·)).mp hj)⟩)
    fun _ hj ↦ hj

@[simp]
theorem map_val_toSentence (m : PCMonomial A) :
    m.toSentence.map NonemptyWord.val = (m.support.sort (· ≤ ·)).map m.wordAt := by
  rw [toSentence, list_map_pmap]; exact list_pmap_eq_map _ _ _ _ fun _ _ ↦ rfl

@[grind =] theorem length_toSentence (m : PCMonomial A) :
    m.toSentence.length = m.support.card := by simp [toSentence]

@[simp, grind =]
theorem size_toSentence (m : PCMonomial A) : m.toSentence.size = m.size := by
  change (m.toSentence.map NonemptyWord.size).sum = m.size
  have h1 : m.toSentence.map NonemptyWord.size =
      (m.support.sort (· ≤ ·)).map fun j ↦ (m.wordAt j).length := by
    have h := congrArg (List.map List.length) m.map_val_toSentence
    simp only [List.map_map, Function.comp_def] at h; exact h
  rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl

@[simp, grind =] theorem toSentence_one : (1 : PCMonomial A).toSentence = [] := by simp [toSentence]
@[simp, grind =] theorem toSentence_wordVar (w : NonemptyWord A) (i : ℕ) :
    (wordVar w i).toSentence = [w] := list_map_val_injective (by simp)
@[simp, grind =] theorem toSentence_var (a : A) (i : ℕ) :
    (var a i).toSentence = [NonemptyWord.singleton a] := by simp [var]

@[simp]
theorem toSentence_eq_nil_iff {m : PCMonomial A} : m.toSentence = [] ↔ m = 1 := by
  refine ⟨fun h ↦ support_eq_empty_iff.mp (Finset.card_eq_zero.mp ?_),
    fun h ↦ h ▸ toSentence_one⟩
  rw [← length_toSentence, h]; rfl

theorem toSentence_wordVar_mul {w : NonemptyWord A} {i : ℕ} {m : PCMonomial A}
    (hi : ∀ k ∈ m.support, i < k) : (wordVar w i * m).toSentence = w :: m.toSentence := by
  apply list_map_val_injective
  have hins : i ∉ m.support := fun h ↦ Nat.lt_irrefl i (hi i h)
  have hsup : (wordVar w i * m).support = insert i m.support := by ext; simp
  have hsort := Finset.sort_insert (· ≤ ·) (fun k hk ↦ (hi k hk).le) hins
  rw [map_val_toSentence, hsup, hsort, List.map_cons, List.map_cons, map_val_toSentence]
  simp only [mul_wordAt, wordAt_wordVar, ↓reduceIte, wordAt_eq_nil_of_notMem hins,
    List.append_nil, List.cons.injEq, true_and]
  exact List.map_congr_left fun k hk ↦ by simp [(hi k ((Finset.mem_sort (· ≤ ·)).mp hk)).ne']

/-- Construct the monomial `x_{I[0], j 0} ⋯ x_{I[k-1], j (k-1)}` for a strictly increasing index
map `j : Fin I.length → ℕ`. -/
def ofStrictInc (I : Sentence A) (j : Fin (List.length I) → ℕ) (_hj : StrictMono j) :
    PCMonomial A :=
  (List.ofFn fun k : Fin (List.length I) ↦ wordVar I[k] (j k)).prod

@[simp] theorem ofStrictInc_nil (j : Fin (List.length ([] : Sentence A)) → ℕ) (hj : StrictMono j) :
    ofStrictInc [] j hj = 1 := rfl

theorem ofStrictInc_cons (w : NonemptyWord A) (I : Sentence A)
    (j : Fin (List.length (w :: I)) → ℕ) (hj : StrictMono j) :
    ofStrictInc (w :: I) j hj =
      wordVar w (j 0) * ofStrictInc I (fun k ↦ j k.succ)
        (fun _ _ h ↦ hj (Fin.succ_lt_succ_iff.mpr h)) := by simp [ofStrictInc, List.ofFn_succ]

theorem support_ofStrictInc_subset (I : Sentence A) (j : Fin (List.length I) → ℕ)
    (hj : StrictMono j) : (ofStrictInc I j hj).support ⊆ Finset.univ.image j := by
  induction I with
  | nil => simp
  | cons w I ih =>
    rw [ofStrictInc_cons, mul_support, support_wordVar]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_image.mp (ih _ _ hx) with ⟨k, _, rfl⟩
      exact Finset.mem_image.mpr ⟨k.succ, Finset.mem_univ _, rfl⟩

@[simp]
theorem toSentence_ofStrictInc (I : Sentence A) (j : Fin (List.length I) → ℕ)
    (hj : StrictMono j) : (ofStrictInc I j hj).toSentence = I := by
  induction I with
  | nil => simp
  | cons w I ih =>
    rw [ofStrictInc_cons, toSentence_wordVar_mul, ih _ fun _ _ h ↦ hj (Fin.succ_lt_succ_iff.mpr h)]
    intro k hk
    rcases Finset.mem_image.mp (support_ofStrictInc_subset _ _ _ hk) with ⟨p, _, rfl⟩
    exact hj p.succ_pos

theorem toSentence_prod_wordVar (I : Sentence A) (j : Fin (List.length I) → ℕ)
    (hj : StrictMono j) :
    ((List.ofFn fun k : Fin (List.length I) ↦ wordVar I[k] (j k)).prod).toSentence = I :=
  toSentence_ofStrictInc I j hj

theorem wordAt_ofStrictInc_apply (I : Sentence A) (j : Fin (List.length I) → ℕ)
    (hj : StrictMono j) (k : Fin (List.length I)) :
    (ofStrictInc I j hj).wordAt (j k) = I[k].val := by
  induction I with
  | nil => exact Fin.elim0 k
  | cons w I ih =>
    let hj' : StrictMono (fun p : Fin (List.length I) ↦ j p.succ) :=
      fun _ _ h ↦ hj (Fin.succ_lt_succ_iff.mpr h)
    rw [ofStrictInc_cons, mul_wordAt]
    induction k using Fin.cases with
    | zero =>
      have h0 : j 0 ∉ (ofStrictInc I (fun p ↦ j p.succ) hj').support := fun hm ↦ by
        rcases Finset.mem_image.mp (support_ofStrictInc_subset _ _ _ hm) with ⟨p, _, hp⟩
        exact (hj p.succ_pos).ne' hp
      simp [wordAt_eq_nil_of_notMem h0]
    | succ p => simp [(hj p.succ_pos).ne', ih _ hj' p]

theorem wordAt_ofStrictInc_of_notMem (I : Sentence A) (j : Fin (List.length I) → ℕ)
    (hj : StrictMono j) {n : ℕ} (hn : ∀ k : Fin (List.length I), j k ≠ n) :
    (ofStrictInc I j hj).wordAt n = [] := by
  refine wordAt_eq_nil_of_notMem fun hmem ↦ ?_
  rcases Finset.mem_image.mp (support_ofStrictInc_subset _ _ _ hmem) with ⟨k, _, hk⟩
  exact hn k hk

theorem toSentence_eq_iff_exists_ofStrictInc {m : PCMonomial A} {I : Sentence A} :
    m.toSentence = I ↔
      ∃ (j : Fin (List.length I) → ℕ) (hj : StrictMono j), m = ofStrictInc I j hj := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, h⟩ ↦ h ▸ toSentence_ofStrictInc I j hj⟩
  let L := m.support.sort (· ≤ ·)
  have hlen : L.length = List.length I := by rw [Finset.length_sort, ← length_toSentence, h]; rfl
  let j : Fin (List.length I) → ℕ := fun k ↦ L[k.1]'(by rw [hlen]; exact k.2)
  have hj : StrictMono j := fun a b hab ↦
    List.pairwise_iff_getElem.mp (Finset.sortedLT_sort m.support).pairwise
      a.1 b.1 (by rw [hlen]; exact a.2) (by rw [hlen]; exact b.2) hab
  refine ⟨j, hj, ext_wordAt fun n ↦ ?_⟩
  by_cases hn : ∃ k : Fin (List.length I), j k = n
  · rcases hn with ⟨k, rfl⟩
    rw [wordAt_ofStrictInc_apply]
    have hmap : (m.toSentence.map NonemptyWord.val)[k.1]'(by simp [h]) =
        (I.map NonemptyWord.val)[k.1]'(by simp) := by simp [h]
    simpa [j, L, map_val_toSentence] using hmap
  · have hnot : ∀ k : Fin (List.length I), j k ≠ n := fun k hk ↦ hn ⟨k, hk⟩
    rw [wordAt_ofStrictInc_of_notMem I j hj hnot, wordAt_eq_nil_of_notMem]
    intro hmem
    obtain ⟨p, hp⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    exact hnot ⟨p, hlen ▸ hp.1⟩ hp.2

/-- The standard monomial realizing sentence `I` at indices `0, 1, ..., I.length - 1`. -/
def stdMonomial (I : Sentence A) : PCMonomial A :=
  ofStrictInc I (fun k : Fin (List.length I) ↦ k.1) Fin.val_strictMono

@[simp]
theorem toSentence_stdMonomial (I : Sentence A) : (stdMonomial I).toSentence = I :=
  toSentence_ofStrictInc I _ Fin.val_strictMono

/-! #### Finite Factorization Pairs -/

/-- Split `m` at prefix lengths `k i hi` into `(m₁, m₂)` with `m₁ * m₂ = m`. -/
def splitPair (m : PCMonomial A) (k : ∀ i ∈ m.support, Fin ((m.wordAt i).length + 1)) :
    PCMonomial A × PCMonomial A :=
  (ofSupportSubset m.support
    (fun i ↦ if hi : i ∈ m.support then (m.wordAt i).take (k i hi).1 else [])
    (fun i hi ↦ by simp [hi]),
   ofSupportSubset m.support
    (fun i ↦ if hi : i ∈ m.support then (m.wordAt i).drop (k i hi).1 else [])
    (fun i hi ↦ by simp [hi]))

/-- The finite set of all factorizations `(m₁, m₂)` with `m₁ * m₂ = m`. -/
def factorPairs (m : PCMonomial A) : Finset (PCMonomial A × PCMonomial A) :=
  (m.support.pi fun i ↦ (Finset.univ : Finset (Fin ((m.wordAt i).length + 1)))).map
    ⟨splitPair m, fun k₁ k₂ h ↦ by
      funext i hi
      have hw := congrArg (fun p : PCMonomial A × PCMonomial A ↦ (p.1.wordAt i).length) h
      simp only [splitPair, wordAt_ofSupportSubset, hi, ↓reduceDIte, List.length_take] at hw
      have h1 : (k₁ i hi).1 ≤ (m.wordAt i).length := Nat.lt_succ_iff.mp (k₁ i hi).2
      have h2 : (k₂ i hi).1 ≤ (m.wordAt i).length := Nat.lt_succ_iff.mp (k₂ i hi).2
      rw [min_eq_left h1, min_eq_left h2] at hw
      exact Fin.ext hw⟩

@[simp, grind =]
theorem mem_factorPairs_iff {m : PCMonomial A} {p : PCMonomial A × PCMonomial A} :
    p ∈ factorPairs m ↔ p.1 * p.2 = m := by
  rcases p with ⟨m₁, m₂⟩
  simp only [factorPairs, Finset.mem_map, Finset.mem_pi, Finset.mem_univ, Prod.ext_iff,
    implies_true, true_and]
  refine ⟨?_, fun hmul ↦ ?_⟩
  · rintro ⟨k, hk1, hk2⟩
    change (splitPair m k).1 = m₁ at hk1
    change (splitPair m k).2 = m₂ at hk2
    rw [← hk1, ← hk2]
    refine ext_wordAt fun i ↦ ?_
    simp only [mul_wordAt, splitPair, wordAt_ofSupportSubset]
    split_ifs with hi
    · exact List.take_append_drop (k i hi).1 (m.wordAt i)
    · simp [wordAt_eq_nil_of_notMem hi]
  · have hw : ∀ i, m₁.wordAt i ++ m₂.wordAt i = m.wordAt i := fun i ↦ by
      simpa [mul_wordAt] using congrArg (fun n : PCMonomial A ↦ n.wordAt i) hmul
    refine ⟨fun i _ ↦ ⟨(m₁.wordAt i).length, by
      have := congrArg List.length (hw i); rw [List.length_append] at this; omega⟩, ?_, ?_⟩
    · change (splitPair m _).1 = m₁
      refine ext_wordAt fun i ↦ ?_
      simp only [splitPair, wordAt_ofSupportSubset]
      split_ifs with hi
      · rw [← hw i, List.take_left]
      · exact (List.append_eq_nil_iff.mp ((hw i).trans (wordAt_eq_nil_of_notMem hi))).1.symm
    · change (splitPair m _).2 = m₂
      refine ext_wordAt fun i ↦ ?_
      simp only [splitPair, wordAt_ofSupportSubset]
      split_ifs with hi
      · rw [← hw i, List.drop_left]
      · exact (List.append_eq_nil_iff.mp ((hw i).trans (wordAt_eq_nil_of_notMem hi))).2.symm

theorem one_self_mem_factorPairs (m : PCMonomial A) : (1, m) ∈ factorPairs m :=
  mem_factorPairs_iff.mpr (one_mul m)

theorem self_one_mem_factorPairs (m : PCMonomial A) : (m, 1) ∈ factorPairs m :=
  mem_factorPairs_iff.mpr (mul_one m)

theorem size_add_of_mem_factorPairs {m : PCMonomial A} {p : PCMonomial A × PCMonomial A}
    (hp : p ∈ factorPairs m) : p.1.size + p.2.size = m.size := by
  rw [← size_mul, mem_factorPairs_iff.mp hp]

/-! #### Action of Index Permutations -/

/-- Action of a permutation `σ : Equiv.Perm ℕ` on `PCMonomial A`, sending `x_{a, i}` to
`x_{a, σ i}`. -/
def renameMonomial (σ : Equiv.Perm ℕ) : PCMonomial A →* PCMonomial A where
  toFun m :=
    { support := m.support.map σ.toEmbedding
      wordAt := fun i ↦ m.wordAt (σ⁻¹ i)
      mem_support_iff := fun i ↦ by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, m.mem_support_iff]
        exact ⟨fun ⟨j, hj, hjEq⟩ ↦ by simpa [← hjEq] using hj, fun h ↦ ⟨σ⁻¹ i, h, by simp⟩⟩ }
  map_one' := ext_wordAt fun _ ↦ rfl
  map_mul' _ _ := ext_wordAt fun _ ↦ rfl

@[simp, grind =] theorem renameMonomial_support (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    (renameMonomial σ m).support = m.support.map σ.toEmbedding := rfl
@[simp, grind =] theorem renameMonomial_wordAt (σ : Equiv.Perm ℕ) (m : PCMonomial A) (i : ℕ) :
    (renameMonomial σ m).wordAt i = m.wordAt (σ⁻¹ i) := rfl
theorem renameMonomial_wordAt_apply (σ : Equiv.Perm ℕ) (m : PCMonomial A) (i : ℕ) :
    (renameMonomial σ m).wordAt (σ i) = m.wordAt i := by simp

@[simp]
theorem renameMonomial_wordVar (σ : Equiv.Perm ℕ) (w : NonemptyWord A) (i : ℕ) :
    renameMonomial σ (wordVar w i) = wordVar w (σ i) := by
  refine ext_wordAt fun j ↦ ?_
  simp only [renameMonomial_wordAt, wordAt_wordVar]
  have hiff : σ⁻¹ j = i ↔ j = σ i := Equiv.Perm.inv_eq_iff_eq
  split_ifs with h1 h2 <;> simp_all

@[simp] theorem renameMonomial_var (σ : Equiv.Perm ℕ) (a : A) (i : ℕ) :
    renameMonomial σ (var a i) = var a (σ i) :=
  renameMonomial_wordVar σ (NonemptyWord.singleton a) i

@[simp, grind =] theorem size_renameMonomial (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    (renameMonomial σ m).size = m.size := by simp [size, Finset.sum_map]

@[simp] theorem renameMonomial_id (m : PCMonomial A) : renameMonomial 1 m = m :=
  ext_wordAt fun _ ↦ by simp

@[simp] theorem renameMonomial_comp (σ τ : Equiv.Perm ℕ) (m : PCMonomial A) :
    renameMonomial (σ * τ) m = renameMonomial σ (renameMonomial τ m) :=
  ext_wordAt fun i ↦ by simp [mul_inv_rev]

theorem renameMonomial_symm_apply (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    renameMonomial σ⁻¹ (renameMonomial σ m) = m := by
  rw [← renameMonomial_comp, inv_mul_cancel, renameMonomial_id]

theorem renameMonomial_apply_symm (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    renameMonomial σ (renameMonomial σ⁻¹ m) = m := by
  rw [← renameMonomial_comp, mul_inv_cancel, renameMonomial_id]

theorem renameMonomial_injective (σ : Equiv.Perm ℕ) :
    Function.Injective (renameMonomial (A := A) σ) :=
  fun _ _ h ↦ by simpa [renameMonomial_symm_apply] using congrArg (renameMonomial σ⁻¹) h

theorem toSentence_renameMonomial_perm (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    (renameMonomial σ m).toSentence.Perm m.toSentence := by
  refine (List.map_perm_map_iff (fun _ _ h ↦ NonemptyWord.ext h)).mp ?_
  rw [← Multiset.coe_eq_coe]
  have hcoe (n : PCMonomial A) :
      ((n.toSentence.map NonemptyWord.val : List (List A)) : Multiset (List A)) =
        n.support.1.map n.wordAt := by
    rw [map_val_toSentence, ← Multiset.map_coe, Finset.sort_eq]
  rw [hcoe, hcoe]
  simp only [renameMonomial_support, Finset.map_val, Equiv.coe_toEmbedding, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp

theorem sort_toSentence_renameMonomial [LinearOrder A] (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    (renameMonomial σ m).toSentence.sort = m.toSentence.sort :=
  Sentence.sort_eq_iff_perm.mpr (toSentence_renameMonomial_perm σ m)

theorem exists_perm_renameMonomial_eq_of_sort_eq [LinearOrder A] {m₁ m₂ : PCMonomial A}
    (h : m₁.toSentence.sort = m₂.toSentence.sort) :
    ∃ σ : Equiv.Perm ℕ, renameMonomial σ m₁ = m₂ := by
  let L₁ := m₁.support.sort (· ≤ ·); let L₂ := m₂.support.sort (· ≤ ·)
  have hp : (L₁.map m₁.wordAt).Perm (L₂.map m₂.wordAt) := by
    rw [← map_val_toSentence, ← map_val_toSentence]
    exact (Sentence.sort_eq_iff_perm.mp h).map NonemptyWord.val
  obtain ⟨e, he⟩ := list_perm_exists_equiv hp
  let f : Fin L₁.length → ℕ := fun i ↦ L₁[i]
  let g : Fin L₁.length → ℕ := fun i ↦
    L₂[(e ⟨i.1, by simp [i.2]⟩).1]'(by have := (e ⟨i.1, by simp [i.2]⟩).isLt; simpa using this)
  have hf : f.Injective := fun a b hab ↦
    Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp hab)
  have hg : g.Injective := fun a b hab ↦ by
    have hidx := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp hab
    exact Fin.ext (Fin.mk.inj (e.injective (Fin.ext hidx)))
  obtain ⟨σ, hσ⟩ := exists_perm_nat_of_inj L₁.length f g hf hg
  refine ⟨σ, ext_wordAt fun j ↦ ?_⟩
  by_cases hj : j ∈ m₂.support
  · obtain ⟨p, hpL, hpeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hj)
    let q : Fin (L₂.map m₂.wordAt).length := ⟨p, by simpa [L₂] using hpL⟩
    let i : Fin L₁.length := ⟨(e.symm q).1, by have := (e.symm q).isLt; simpa using this⟩
    have hgi : g i = j := by
      have heq : (⟨i.1, by simp [i.2]⟩ : Fin (L₁.map m₁.wordAt).length) = e.symm q := Fin.ext rfl
      simp only [g, heq, Equiv.apply_symm_apply, q]; exact hpeq
    have hinv : σ⁻¹ j = f i := by simp [← (hσ i).trans hgi]
    rw [renameMonomial_wordAt, hinv]
    simpa [f, g, hgi] using he ⟨i.1, by simp [i.2]⟩
  · have hinv : σ⁻¹ j ∉ m₁.support := fun hmem ↦ by
      obtain ⟨p, hpL, hpeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hmem)
      have hpL' : p < L₁.length := by simpa [L₁] using hpL
      have hmem₂ : g ⟨p, hpL'⟩ ∈ L₂ := List.getElem_mem _
      have hEq : σ (f ⟨p, hpL'⟩) = j := by change σ L₁[p] = j; rw [hpeq]; simp
      rw [hσ ⟨p, hpL'⟩] at hEq
      exact hj (hEq ▸ (Finset.mem_sort (· ≤ ·)).mp hmem₂)
    rw [renameMonomial_wordAt, wordAt_eq_nil_of_notMem hinv, wordAt_eq_nil_of_notMem hj]

/-! #### Action of Order Embeddings -/

/-- Pushforward of a monomial along a strictly increasing map `φ : ℕ ↪o ℕ`, sending `x_{a, i}` to
`x_{a, φ i}`. -/
noncomputable def mapOrderEmb (φ : ℕ ↪o ℕ) : PCMonomial A →* PCMonomial A where
  toFun m :=
    let _ := Classical.propDecidable
    { support := m.support.map φ.toEmbedding
      wordAt := fun j ↦ if h : ∃ k, φ k = j then m.wordAt h.choose else []
      mem_support_iff := fun j ↦ by
        simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
        refine ⟨?_, fun hne ↦ ?_⟩
        · rintro ⟨k, hk, rfl⟩
          have hEx : ∃ k', φ k' = φ k := ⟨k, rfl⟩
          simp only [hEx, ↓reduceDIte, φ.injective hEx.choose_spec]
          exact wordAt_ne_nil_of_mem hk
        · split_ifs at hne with hEx
          · exact ⟨hEx.choose, (m.mem_support_iff _).mpr hne, hEx.choose_spec⟩
          · exact absurd rfl hne }
  map_one' := ext_wordAt fun j ↦ by classical dsimp only; split_ifs <;> simp
  map_mul' _ _ := ext_wordAt fun j ↦ by classical simp only [mul_wordAt]; split_ifs <;> rfl

@[simp, grind =] theorem mapOrderEmb_support (φ : ℕ ↪o ℕ) (m : PCMonomial A) :
    (mapOrderEmb φ m).support = m.support.map φ.toEmbedding := rfl

@[simp]
theorem mapOrderEmb_wordAt_apply (φ : ℕ ↪o ℕ) (m : PCMonomial A) (k : ℕ) :
    (mapOrderEmb φ m).wordAt (φ k) = m.wordAt k := by
  classical
  change (if h : ∃ k', φ k' = φ k then m.wordAt h.choose else []) = m.wordAt k
  have hEx : ∃ k', φ k' = φ k := ⟨k, rfl⟩
  simp only [hEx, ↓reduceDIte, φ.injective hEx.choose_spec]

theorem mapOrderEmb_wordAt_of_notMem_range (φ : ℕ ↪o ℕ) (m : PCMonomial A) {j : ℕ}
    (hj : j ∉ Set.range φ) : (mapOrderEmb φ m).wordAt j = [] := by
  classical
  change (if h : ∃ k, φ k = j then m.wordAt h.choose else []) = []
  have hNot : ¬ ∃ k, φ k = j := fun h ↦ hj h
  simp [hNot]

@[simp]
theorem mapOrderEmb_wordVar (φ : ℕ ↪o ℕ) (w : NonemptyWord A) (i : ℕ) :
    mapOrderEmb φ (wordVar w i) = wordVar w (φ i) := by
  refine ext_wordAt fun j ↦ ?_
  by_cases hj : ∃ k, φ k = j
  · rcases hj with ⟨k, rfl⟩; simp [φ.injective.eq_iff]
  · have hne : j ≠ φ i := fun h ↦ hj ⟨i, h.symm⟩
    simp [mapOrderEmb_wordAt_of_notMem_range φ _ hj, hne]

@[simp] theorem mapOrderEmb_var (φ : ℕ ↪o ℕ) (a : A) (i : ℕ) :
    mapOrderEmb φ (var a i) = var a (φ i) :=
  mapOrderEmb_wordVar φ (NonemptyWord.singleton a) i

@[simp] theorem mapOrderEmb_id (m : PCMonomial A) : mapOrderEmb (OrderEmbedding.id ℕ) m = m :=
  ext_wordAt fun k ↦ mapOrderEmb_wordAt_apply (OrderEmbedding.id ℕ) m k

theorem mapOrderEmb_comp (φ ψ : ℕ ↪o ℕ) (m : PCMonomial A) :
    mapOrderEmb (φ.comp ψ) m = mapOrderEmb ψ (mapOrderEmb φ m) := by
  refine ext_wordAt fun j ↦ ?_
  by_cases hψ : ∃ y, ψ y = j
  · rcases hψ with ⟨y, rfl⟩
    rw [mapOrderEmb_wordAt_apply]
    by_cases hφ : ∃ x, φ x = y
    · rcases hφ with ⟨x, rfl⟩
      change (mapOrderEmb (φ.comp ψ) m).wordAt ((φ.comp ψ) x) = _
      rw [mapOrderEmb_wordAt_apply, mapOrderEmb_wordAt_apply]
    · rw [mapOrderEmb_wordAt_of_notMem_range (φ.comp ψ) m fun ⟨x, hx⟩ ↦ hφ ⟨x, ψ.injective hx⟩,
        mapOrderEmb_wordAt_of_notMem_range φ m hφ]
  · rw [mapOrderEmb_wordAt_of_notMem_range (φ.comp ψ) m fun ⟨x, hx⟩ ↦ hψ ⟨φ x, hx⟩,
      mapOrderEmb_wordAt_of_notMem_range ψ _ hψ]

theorem mapOrderEmb_injective (φ : ℕ ↪o ℕ) : Function.Injective (mapOrderEmb (A := A) φ) :=
  fun _ _ h ↦ ext_wordAt fun k ↦ by simpa using congrArg (fun m : PCMonomial A ↦ m.wordAt (φ k)) h

@[simp, grind =] theorem size_mapOrderEmb (φ : ℕ ↪o ℕ) (m : PCMonomial A) :
    (mapOrderEmb φ m).size = m.size := by simp [size, Finset.sum_map]

@[simp, grind =]
theorem toSentence_mapOrderEmb (φ : ℕ ↪o ℕ) (m : PCMonomial A) :
    (mapOrderEmb φ m).toSentence = m.toSentence := by
  apply list_map_val_injective
  rw [map_val_toSentence, map_val_toSentence, mapOrderEmb_support,
    ← StrictMonoOn.map_finsetSort φ.toEmbedding m.support (φ.strictMono.strictMonoOn _),
    List.map_map]
  exact List.map_congr_left fun k _ ↦ mapOrderEmb_wordAt_apply φ m k

theorem exists_mul_eq_of_mul_eq_mapOrderEmb (φ : ℕ ↪o ℕ) {m m₁ m₂ : PCMonomial A}
    (h : m₁ * m₂ = mapOrderEmb φ m) :
    ∃ m₁' m₂' : PCMonomial A,
      mapOrderEmb φ m₁' = m₁ ∧ mapOrderEmb φ m₂' = m₂ ∧ m₁' * m₂' = m := by
  have hw : ∀ j, m₁.wordAt j ++ m₂.wordAt j = (mapOrderEmb φ m).wordAt j := fun j ↦ by
    simpa [mul_wordAt] using congrArg (fun n : PCMonomial A ↦ n.wordAt j) h
  have hnil (k : ℕ) (hk : k ∉ m.support) : m₁.wordAt (φ k) = [] ∧ m₂.wordAt (φ k) = [] :=
    List.append_eq_nil_iff.mp
      (by rw [hw (φ k), mapOrderEmb_wordAt_apply, wordAt_eq_nil_of_notMem hk])
  let m₁' := ofSupportSubset m.support (fun k ↦ m₁.wordAt (φ k)) fun k hk ↦ (hnil k hk).1
  let m₂' := ofSupportSubset m.support (fun k ↦ m₂.wordAt (φ k)) fun k hk ↦ (hnil k hk).2
  refine ⟨m₁', m₂', ext_wordAt fun j ↦ ?_, ext_wordAt fun j ↦ ?_, ext_wordAt fun k ↦ ?_⟩
  · by_cases hj : ∃ k, φ k = j
    · rcases hj with ⟨k, rfl⟩; simp [m₁']
    · have h0 := (hw j).trans (mapOrderEmb_wordAt_of_notMem_range φ m hj)
      rw [mapOrderEmb_wordAt_of_notMem_range φ m₁' hj, (List.append_eq_nil_iff.mp h0).1]
  · by_cases hj : ∃ k, φ k = j
    · rcases hj with ⟨k, rfl⟩; simp [m₂']
    · have h0 := (hw j).trans (mapOrderEmb_wordAt_of_notMem_range φ m hj)
      rw [mapOrderEmb_wordAt_of_notMem_range φ m₂' hj, (List.append_eq_nil_iff.mp h0).2]
  · simp [m₁', m₂', hw (φ k)]

theorem exists_orderEmb_mapOrderEmb_stdMonomial {I : Sentence A} {j : Fin (List.length I) → ℕ}
    (hj : StrictMono j) :
    ∃ φ : ℕ ↪o ℕ, mapOrderEmb φ (stdMonomial I) = ofStrictInc I j hj := by
  by_cases hlen : List.length I = 0
  · obtain rfl : I = [] := List.length_eq_zero_iff.mp hlen
    exact ⟨OrderEmbedding.id ℕ, by simp [stdMonomial]⟩
  · let lastIdx : Fin (List.length I) :=
      ⟨List.length I - 1, Nat.sub_lt (Nat.pos_of_ne_zero hlen) Nat.one_pos⟩
    let φfun : ℕ → ℕ := fun x ↦
      if hx : x < List.length I then j ⟨x, hx⟩ else j lastIdx + (x - List.length I + 1)
    have hφ : StrictMono φfun := fun x y hxy ↦ by
      dsimp only [φfun]
      split_ifs with hx hy hy
      · exact hj (Fin.mk_lt_mk.mpr hxy)
      · have hjle := hj.monotone (show (⟨x, hx⟩ : Fin (List.length I)) ≤ lastIdx from
          Nat.le_sub_one_of_lt hx)
        omega
      · omega
      · omega
    refine ⟨OrderEmbedding.ofStrictMono φfun hφ, ext_wordAt fun n ↦ ?_⟩
    by_cases hn : ∃ k : Fin (List.length I), j k = n
    · rcases hn with ⟨k, rfl⟩
      have hk : φfun k.1 = j k := by simp [φfun, k.2]
      rw [← hk]
      change (mapOrderEmb (OrderEmbedding.ofStrictMono φfun hφ) (stdMonomial I)).wordAt
          (OrderEmbedding.ofStrictMono φfun hφ k.1) = _
      rw [mapOrderEmb_wordAt_apply, stdMonomial, wordAt_ofStrictInc_apply, hk,
        wordAt_ofStrictInc_apply]
    · have hnot : ∀ k : Fin (List.length I), j k ≠ n := fun k hk ↦ hn ⟨k, hk⟩
      rw [wordAt_ofStrictInc_of_notMem I j hj hnot]
      by_cases hrg : ∃ x : ℕ, φfun x = n
      · rcases hrg with ⟨x, hx⟩
        have hxge : List.length I ≤ x := by_contra fun hlt ↦ by
          have hxlt := not_le.mp hlt
          simp only [φfun, hxlt, ↓reduceDIte] at hx
          exact hnot ⟨x, hxlt⟩ hx
        rw [← hx]
        change (mapOrderEmb (OrderEmbedding.ofStrictMono φfun hφ) (stdMonomial I)).wordAt
            (OrderEmbedding.ofStrictMono φfun hφ x) = []
        rw [mapOrderEmb_wordAt_apply, stdMonomial]
        exact wordAt_ofStrictInc_of_notMem I _ Fin.val_strictMono fun k hk ↦ by omega
      · exact mapOrderEmb_wordAt_of_notMem_range (OrderEmbedding.ofStrictMono φfun hφ) _ hrg

/-! #### Color Forgetting and Uncoloring Fibers -/

/-- Map all colors in a monomial via `f : A → B`. -/
def uncolorMonomial (f : A → B) : PCMonomial A →* PCMonomial B where
  toFun m :=
    { support := m.support
      wordAt := fun i ↦ (m.wordAt i).map f
      mem_support_iff := fun i ↦ by rw [m.mem_support_iff, ne_eq, ne_eq, List.map_eq_nil_iff] }
  map_one' := ext_wordAt fun _ ↦ rfl
  map_mul' _ _ := ext_wordAt fun _ ↦ by simp [List.map_append]

@[simp, grind =] theorem uncolorMonomial_support (f : A → B) (m : PCMonomial A) :
    (uncolorMonomial f m).support = m.support := rfl
@[simp, grind =] theorem uncolorMonomial_wordAt (f : A → B) (m : PCMonomial A) (i : ℕ) :
    (uncolorMonomial f m).wordAt i = (m.wordAt i).map f := rfl

@[simp, grind =]
theorem uncolorMonomial_wordVar (f : A → B) (w : NonemptyWord A) (i : ℕ) :
    uncolorMonomial f (wordVar w i) = wordVar (w.mapColors f) i := by
  refine ext_wordAt fun j ↦ ?_
  simp only [uncolorMonomial_wordAt, wordAt_wordVar, NonemptyWord.val_mapColors]; split_ifs <;> rfl

@[simp, grind =] theorem uncolorMonomial_var (f : A → B) (a : A) (i : ℕ) :
    uncolorMonomial f (var a i) = var (f a) i :=
  uncolorMonomial_wordVar f (NonemptyWord.singleton a) i

@[simp, grind =] theorem size_uncolorMonomial (f : A → B) (m : PCMonomial A) :
    (uncolorMonomial f m).size = m.size := by simp [size]

theorem toSentence_uncolorMonomial (f : A → B) (m : PCMonomial A) :
    (uncolorMonomial f m).toSentence = m.toSentence.map (NonemptyWord.mapColors f) := by
  apply list_map_val_injective
  rw [map_val_toSentence, uncolorMonomial_support]
  have h1 : (m.support.sort (· ≤ ·)).map (uncolorMonomial f m).wordAt =
      ((m.support.sort (· ≤ ·)).map m.wordAt).map (List.map f) := by
    rw [List.map_map]; rfl
  rw [h1, ← map_val_toSentence, List.map_map, List.map_map]
  exact List.map_congr_left fun w _ ↦ (NonemptyWord.val_mapColors f w).symm

/-- Forget all colors, sending `PCMonomial A` to `PCMonomial Unit`. -/
def uncolorUnit : PCMonomial A →* PCMonomial Unit := uncolorMonomial fun _ ↦ ()

@[simp]
theorem uncolorUnit_eq_one_iff {m : PCMonomial A} : uncolorUnit m = 1 ↔ m = 1 := by
  rw [← support_eq_empty_iff, ← support_eq_empty_iff]; rfl

@[simp]
theorem uncolorMonomial_renameMonomial (f : A → B) (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    uncolorMonomial f (renameMonomial σ m) = renameMonomial σ (uncolorMonomial f m) :=
  ext_wordAt fun _ ↦ rfl

theorem uncolorMonomial_mapOrderEmb (f : A → B) (φ : ℕ ↪o ℕ) (m : PCMonomial A) :
    uncolorMonomial f (mapOrderEmb φ m) = mapOrderEmb φ (uncolorMonomial f m) := by
  refine ext_wordAt fun j ↦ ?_
  by_cases hj : ∃ k, φ k = j
  · rcases hj with ⟨k, rfl⟩; simp
  · simp [mapOrderEmb_wordAt_of_notMem_range φ _ hj]

/-- Construct the colored monomial over `m'` with position-wise letters `c`. -/
def fiberMonomial (m' : PCMonomial Unit)
    (c : ∀ i ∈ m'.support, Fin (m'.wordAt i).length → A) : PCMonomial A where
  support := m'.support
  wordAt i := if hi : i ∈ m'.support then List.ofFn (c i hi) else []
  mem_support_iff i := by
    split_ifs with hi
    · refine iff_of_true hi fun hnil ↦ ?_
      have hlen : (List.ofFn (c i hi)).length = 0 := by rw [hnil, List.length_nil]
      rw [List.length_ofFn] at hlen
      have hpos := List.length_pos_of_ne_nil (wordAt_ne_nil_of_mem hi)
      omega
    · exact iff_of_false hi (not_not.mpr rfl)

/-- The finite set of all monomials `m : PCMonomial A` whose uncoloring equals `m'`. -/
def uncolorFibers [Fintype A] (m' : PCMonomial Unit) : Finset (PCMonomial A) :=
  (m'.support.pi fun i ↦ (Finset.univ : Finset (Fin (m'.wordAt i).length → A))).map
    ⟨fiberMonomial m', fun c₁ c₂ h ↦ by
      funext i hi k
      have hw := congrArg (fun m : PCMonomial A ↦ (m.wordAt i)[k.1]?) h
      simp only [fiberMonomial, hi, ↓reduceDIte, List.getElem?_ofFn, k.isLt] at hw
      simpa using hw⟩

@[simp, grind =]
theorem mem_uncolorFibers_iff [Fintype A] {m : PCMonomial A} {m' : PCMonomial Unit} :
    m ∈ uncolorFibers m' ↔ uncolorUnit m = m' := by
  simp only [uncolorFibers, Finset.mem_map, Finset.mem_pi, Finset.mem_univ, implies_true, true_and]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, hc⟩
    change fiberMonomial m' c = m at hc
    subst hc
    refine ext_wordAt fun i ↦ List.ext_getElem ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
    simp only [uncolorUnit, uncolorMonomial_wordAt, fiberMonomial, List.length_map]
    split_ifs with hi <;> simp [hi, wordAt_eq_nil_of_notMem]
  · have hsup : m.support = m'.support := congrArg PCMonomial.support h
    have hlen : ∀ i, (m.wordAt i).length = (m'.wordAt i).length := fun i ↦ by
      simpa [uncolorUnit] using congrArg (fun n : PCMonomial Unit ↦ (n.wordAt i).length) h
    refine ⟨fun i _ k ↦ (m.wordAt i)[k.1]'(by rw [hlen i]; exact k.2), ?_⟩
    change fiberMonomial m' _ = m
    refine ext_wordAt fun i ↦ ?_
    simp only [fiberMonomial]
    split_ifs with hi
    · exact List.ext_getElem (by simp [hlen i]) fun k _ _ ↦ by simp
    · exact (wordAt_eq_nil_of_notMem (hsup ▸ hi)).symm

end PCMonomial

end PCMonomials

/-! ### Degree-Bounded Formal Power Series -/

section PCSeriesSection

/-- Formal power series in the partially commutative variables `{x_{a, i} | a ∈ A, i ∈ ℕ}` over
`ℚ` with bounded total degree. -/
@[ext]
structure PCSeries (A : Type*) where
  /-- Coefficient of the monomial `m`. -/
  coeff : PCMonomial A → ℚ
  /-- Degree bound: coefficients vanish above some finite degree `N`. -/
  bdd : ∃ N : ℕ, ∀ m : PCMonomial A, N < m.size → coeff m = 0

namespace PCSeries

variable {A : Type*}

instance : SMul ℚ (PCSeries A) where
  smul q f := ⟨fun m ↦ q * f.coeff m, by
    obtain ⟨N, hN⟩ := f.bdd; exact ⟨N, fun m hm ↦ by simp [hN m hm]⟩⟩

@[simp, grind =] theorem smul_coeff (q : ℚ) (f : PCSeries A) (m : PCMonomial A) :
    (q • f).coeff m = q * f.coeff m := rfl

private lemma sum_factorPairs_one_left (m : PCMonomial A) (F : PCMonomial A → PCMonomial A → ℚ)
    (h0 : ∀ {a b : PCMonomial A}, a ≠ 1 → F a b = 0) :
    ∑ p ∈ PCMonomial.factorPairs m, F p.1 p.2 = F 1 m := by
  rw [Finset.sum_eq_single (1, m)]
  · intro p hp hne
    exact h0 fun h ↦ by
      have hm := PCMonomial.mem_factorPairs_iff.mp hp
      rw [h, one_mul] at hm
      exact hne (Prod.ext h hm)
  · intro h; exact absurd (PCMonomial.one_self_mem_factorPairs m) h

private lemma sum_factorPairs_one_right (m : PCMonomial A) (F : PCMonomial A → PCMonomial A → ℚ)
    (h0 : ∀ {a b : PCMonomial A}, b ≠ 1 → F a b = 0) :
    ∑ p ∈ PCMonomial.factorPairs m, F p.1 p.2 = F m 1 := by
  rw [Finset.sum_eq_single (m, 1)]
  · intro p hp hne
    exact h0 fun h ↦ by
      have hm := PCMonomial.mem_factorPairs_iff.mp hp
      rw [h, mul_one] at hm
      exact hne (Prod.ext hm h)
  · intro h; exact absurd (PCMonomial.self_one_mem_factorPairs m) h

private lemma support_ne_empty_of_pos {m : PCMonomial A} (hm : 0 < m.size) : m.support ≠ ∅ :=
  fun h ↦ by
    rw [PCMonomial.support_eq_empty_iff.mp h, PCMonomial.size_one] at hm
    exact Nat.lt_irrefl 0 hm

instance : Ring (PCSeries A) where
  zero := ⟨fun _ ↦ 0, ⟨0, fun _ _ ↦ rfl⟩⟩
  one := ⟨fun m ↦ if m.support = ∅ then 1 else 0,
    ⟨0, fun _ hm ↦ by simp [support_ne_empty_of_pos hm]⟩⟩
  add f g := ⟨fun m ↦ f.coeff m + g.coeff m, by
    obtain ⟨Nf, hf⟩ := f.bdd; obtain ⟨Ng, hg⟩ := g.bdd
    exact ⟨max Nf Ng, fun m hm ↦ by
      rw [hf m (lt_of_le_of_lt (le_max_left _ _) hm),
        hg m (lt_of_le_of_lt (le_max_right _ _) hm), add_zero]⟩⟩
  neg f := ⟨fun m ↦ -f.coeff m, by
    obtain ⟨N, hN⟩ := f.bdd; exact ⟨N, fun m hm ↦ by simp [hN m hm]⟩⟩
  mul f g := ⟨fun m ↦ ∑ p ∈ PCMonomial.factorPairs m, f.coeff p.1 * g.coeff p.2, by
    obtain ⟨Nf, hf⟩ := f.bdd; obtain ⟨Ng, hg⟩ := g.bdd
    refine ⟨Nf + Ng, fun m hm ↦ Finset.sum_eq_zero fun p hp ↦ ?_⟩
    have hsz := PCMonomial.size_add_of_mem_factorPairs hp
    by_cases h1 : Nf < p.1.size
    · simp [hf p.1 h1]
    · simp [hg p.2 (by omega)]⟩
  nsmul := fun n f ↦ (n : ℚ) • f
  zsmul := fun z f ↦ (z : ℚ) • f
  nsmul_zero f := by ext m; change ((0 : ℕ) : ℚ) * f.coeff m = 0; simp
  nsmul_succ n f := by
    ext m
    change ((n + 1 : ℕ) : ℚ) * f.coeff m = (n : ℚ) * f.coeff m + f.coeff m
    simp [add_mul]
  zsmul_zero' f := by ext m; change ((0 : ℤ) : ℚ) * f.coeff m = 0; simp
  zsmul_succ' n f := by
    ext m
    change ((n.succ : ℤ) : ℚ) * f.coeff m = (n : ℤ) * f.coeff m + f.coeff m
    simp [add_mul]
  zsmul_neg' n f := by
    ext m
    change ((Int.negSucc n : ℤ) : ℚ) * f.coeff m = -(((n.succ : ℤ) : ℚ) * f.coeff m)
    simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_succ]
    rw [neg_mul]
  natCast n := ⟨fun m ↦ if m.support = ∅ then (n : ℚ) else 0,
    ⟨0, fun _ hm ↦ by simp [support_ne_empty_of_pos hm]⟩⟩
  intCast z := ⟨fun m ↦ if m.support = ∅ then (z : ℚ) else 0,
    ⟨0, fun _ hm ↦ by simp [support_ne_empty_of_pos hm]⟩⟩
  natCast_zero := by ext m; change (if m.support = ∅ then ((0 : ℕ) : ℚ) else 0) = 0; simp
  natCast_succ n := by
    ext m
    change (if m.support = ∅ then ((n + 1 : ℕ) : ℚ) else 0) =
      (if m.support = ∅ then (n : ℚ) else 0) + (if m.support = ∅ then (1 : ℚ) else 0)
    split_ifs <;> simp
  intCast_ofNat n := by ext m; rfl
  intCast_negSucc n := by
    ext m
    change (if m.support = ∅ then ((Int.negSucc n : ℤ) : ℚ) else 0) =
      -(if m.support = ∅ then ((n + 1 : ℕ) : ℚ) else 0)
    split_ifs <;> simp [Int.negSucc_eq]
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  left_distrib f g h := by
    ext m
    change ∑ p ∈ PCMonomial.factorPairs m, f.coeff p.1 * (g.coeff p.2 + h.coeff p.2) = _
    simp only [mul_add, Finset.sum_add_distrib]; rfl
  right_distrib f g h := by
    ext m
    change ∑ p ∈ PCMonomial.factorPairs m, (f.coeff p.1 + g.coeff p.1) * h.coeff p.2 = _
    simp only [add_mul, Finset.sum_add_distrib]; rfl
  zero_mul f := by
    ext m; change ∑ p ∈ PCMonomial.factorPairs m, (0 : ℚ) * f.coeff p.2 = 0; simp
  mul_zero f := by
    ext m; change ∑ p ∈ PCMonomial.factorPairs m, f.coeff p.1 * (0 : ℚ) = 0; simp
  one_mul f := by
    ext m
    change ∑ p ∈ PCMonomial.factorPairs m, (if p.1.support = ∅ then (1 : ℚ) else 0) *
      f.coeff p.2 = f.coeff m
    rw [sum_factorPairs_one_left m (fun a b ↦ (if a.support = ∅ then (1 : ℚ) else 0) * f.coeff b)
      fun {a _} ha ↦ by
        simp [show a.support ≠ ∅ from fun h ↦ ha (PCMonomial.support_eq_empty_iff.mp h)]]
    simp
  mul_one f := by
    ext m
    change ∑ p ∈ PCMonomial.factorPairs m, f.coeff p.1 *
      (if p.2.support = ∅ then (1 : ℚ) else 0) = f.coeff m
    rw [sum_factorPairs_one_right m (fun a b ↦ f.coeff a * (if b.support = ∅ then (1 : ℚ) else 0))
      fun {_ b} hb ↦ by
        simp [show b.support ≠ ∅ from fun h ↦ hb (PCMonomial.support_eq_empty_iff.mp h)]]
    simp
  mul_assoc f g h := by
    ext m
    change ∑ p ∈ PCMonomial.factorPairs m,
        (∑ q ∈ PCMonomial.factorPairs p.1, f.coeff q.1 * g.coeff q.2) * h.coeff p.2 =
      ∑ r ∈ PCMonomial.factorPairs m,
        f.coeff r.1 * ∑ s ∈ PCMonomial.factorPairs r.2, g.coeff s.1 * h.coeff s.2
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    trans ∑ x ∈ (PCMonomial.factorPairs m).sigma (fun p ↦ PCMonomial.factorPairs p.1),
        f.coeff x.2.1 * g.coeff x.2.2 * h.coeff x.1.2
    · rw [Finset.sum_sigma']
    symm
    trans ∑ y ∈ (PCMonomial.factorPairs m).sigma (fun r ↦ PCMonomial.factorPairs r.2),
        f.coeff y.1.1 * (g.coeff y.2.1 * h.coeff y.2.2)
    · rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, PCMonomial.mem_factorPairs_iff,
        PCMonomial.mem_factorPairs_iff] at hx ⊢
      exact ⟨by rw [← mul_assoc, hx.2, hx.1], rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, PCMonomial.mem_factorPairs_iff,
        PCMonomial.mem_factorPairs_iff] at hx₁ hx₂
      have h1 : x₁.2.1 = x₂.2.1 := congrArg (fun y ↦ y.1.1) heq
      have h2 : x₁.2.2 = x₂.2.2 := congrArg (fun y ↦ y.2.1) heq
      have h3 : x₁.1.2 = x₂.1.2 := congrArg (fun y ↦ y.2.2) heq
      exact Sigma.ext (Prod.ext (by rw [← hx₁.2, ← hx₂.2, h1, h2]) h3)
        (heq_of_eq (Prod.ext h1 h2))
    · intro y hy
      rw [Finset.mem_sigma, PCMonomial.mem_factorPairs_iff,
        PCMonomial.mem_factorPairs_iff] at hy
      refine ⟨⟨(y.1.1 * y.2.1, y.2.2), (y.1.1, y.2.1)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, PCMonomial.mem_factorPairs_iff,
          PCMonomial.mem_factorPairs_iff]
        exact ⟨by rw [mul_assoc, hy.2, hy.1], rfl⟩
      · exact Sigma.ext (Prod.ext rfl (by rw [← hy.2]))
          (heq_of_eq (Prod.ext rfl rfl))
    · intro _ _; exact mul_assoc _ _ _

@[simp, grind =] theorem zero_coeff (m : PCMonomial A) : (0 : PCSeries A).coeff m = 0 := rfl
@[simp, grind =] theorem add_coeff (f g : PCSeries A) (m : PCMonomial A) :
    (f + g).coeff m = f.coeff m + g.coeff m := rfl
@[simp, grind =] theorem neg_coeff (f : PCSeries A) (m : PCMonomial A) :
    (-f).coeff m = -f.coeff m := rfl
@[simp, grind =] theorem sub_coeff (f g : PCSeries A) (m : PCMonomial A) :
    (f - g).coeff m = f.coeff m - g.coeff m := by
  rw [sub_eq_add_neg, add_coeff, neg_coeff, sub_eq_add_neg]

@[simp]
theorem one_coeff_one : (1 : PCSeries A).coeff 1 = 1 := by
  change (if (1 : PCMonomial A).support = ∅ then (1 : ℚ) else 0) = 1; simp

@[simp]
theorem one_coeff_of_ne {m : PCMonomial A} (hm : m ≠ 1) : (1 : PCSeries A).coeff m = 0 := by
  change (if m.support = ∅ then (1 : ℚ) else 0) = 0
  have hsup : m.support ≠ ∅ := fun h ↦ hm (PCMonomial.support_eq_empty_iff.mp h)
  simp [hsup]

theorem one_coeff [DecidableEq A] (m : PCMonomial A) :
    (1 : PCSeries A).coeff m = if m = 1 then 1 else 0 := by
  split_ifs with h
  · subst h; exact one_coeff_one
  · exact one_coeff_of_ne h

theorem mul_coeff (f g : PCSeries A) (m : PCMonomial A) :
    (f * g).coeff m = ∑ p ∈ PCMonomial.factorPairs m, f.coeff p.1 * g.coeff p.2 := rfl

@[simp]
theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → PCSeries A) (m : PCMonomial A) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

instance : Algebra ℚ (PCSeries A) where
  algebraMap :=
    { toFun := fun q ↦ q • (1 : PCSeries A)
      map_one' := by ext m; simp
      map_mul' := fun q₁ q₂ ↦ by
        ext m
        change ((q₁ * q₂) • (1 : PCSeries A)).coeff m =
          (q₁ • (1 : PCSeries A) * q₂ • (1 : PCSeries A)).coeff m
        rw [mul_coeff, sum_factorPairs_one_left m
          (fun a b ↦ (q₁ • (1 : PCSeries A)).coeff a * (q₂ • (1 : PCSeries A)).coeff b)
          (fun {a _} ha ↦ by simp [ha])]
        by_cases hm : m = 1
        · subst hm; simp
        · simp [hm]
      map_zero' := by ext m; simp
      map_add' := fun q₁ q₂ ↦ by ext m; simp [add_mul] }
  commutes' := fun q f ↦ by
    ext m
    change (q • (1 : PCSeries A) * f).coeff m = (f * q • (1 : PCSeries A)).coeff m
    rw [mul_coeff, mul_coeff,
      sum_factorPairs_one_left m (fun a b ↦ (q • (1 : PCSeries A)).coeff a * f.coeff b)
        (fun {a _} ha ↦ by simp [ha]),
      sum_factorPairs_one_right m (fun a b ↦ f.coeff a * (q • (1 : PCSeries A)).coeff b)
        (fun {_ b} hb ↦ by simp [hb])]
    simp [mul_comm]
  smul_def' := fun q f ↦ by
    ext m
    change (q • f).coeff m = (q • (1 : PCSeries A) * f).coeff m
    rw [mul_coeff,
      sum_factorPairs_one_left m (fun a b ↦ (q • (1 : PCSeries A)).coeff a * f.coeff b)
        (fun {a _} ha ↦ by simp [ha])]
    simp

@[simp]
theorem algebraMap_coeff_one (q : ℚ) : (algebraMap ℚ (PCSeries A) q).coeff 1 = q := by
  change (q • (1 : PCSeries A)).coeff 1 = q; simp

@[simp]
theorem algebraMap_coeff_of_ne (q : ℚ) {m : PCMonomial A} (hm : m ≠ 1) :
    (algebraMap ℚ (PCSeries A) q).coeff m = 0 := by
  change (q • (1 : PCSeries A)).coeff m = 0; simp [hm]

/-! #### Monomial Series and Partial Commutativity -/

/-- The series `c * m` supported on a single monomial `m`. -/
noncomputable def monomial (m : PCMonomial A) (c : ℚ) : PCSeries A := by
  classical
  exact ⟨fun n ↦ if n = m then c else 0, ⟨m.size, fun n hn ↦ by
    split_ifs with h
    · subst h; exact absurd hn (Nat.lt_irrefl _)
    · rfl⟩⟩

@[simp] theorem monomial_coeff_self (m : PCMonomial A) (c : ℚ) : (monomial m c).coeff m = c := by
  classical simp [monomial]

@[simp] theorem monomial_coeff_of_ne {m n : PCMonomial A} (c : ℚ) (h : n ≠ m) :
    (monomial m c).coeff n = 0 := by
  classical simp [monomial, h]

theorem monomial_coeff [DecidableEq A] (m : PCMonomial A) (c : ℚ) (n : PCMonomial A) :
    (monomial m c).coeff n = if n = m then c else 0 := by
  split_ifs with h
  · rw [h]; exact monomial_coeff_self m c
  · exact monomial_coeff_of_ne c h

@[simp]
theorem monomial_zero (m : PCMonomial A) : monomial m 0 = 0 := by
  ext n; by_cases hn : n = m <;> simp [hn]

@[simp]
theorem smul_monomial (q : ℚ) (m : PCMonomial A) (c : ℚ) :
    q • monomial m c = monomial m (q * c) := by
  ext n; by_cases hn : n = m <;> simp [hn]

@[simp]
theorem monomial_mul_monomial (m₁ m₂ : PCMonomial A) (c₁ c₂ : ℚ) :
    monomial m₁ c₁ * monomial m₂ c₂ = monomial (m₁ * m₂) (c₁ * c₂) := by
  ext n
  rw [mul_coeff]
  by_cases hn : n = m₁ * m₂
  · rw [hn, monomial_coeff_self, Finset.sum_eq_single (m₁, m₂)]
    · rw [monomial_coeff_self, monomial_coeff_self]
    · intro p _ hne
      by_cases h1 : p.1 = m₁
      · rw [monomial_coeff_of_ne _ (fun h2 ↦ hne (Prod.ext h1 h2)), mul_zero]
      · rw [monomial_coeff_of_ne _ h1, zero_mul]
    · intro h
      have hmem : (m₁, m₂) ∈ PCMonomial.factorPairs (m₁ * m₂) :=
        PCMonomial.mem_factorPairs_iff.mpr rfl
      exact absurd hmem h
  · rw [monomial_coeff_of_ne _ hn, Finset.sum_eq_zero]
    intro p hp
    have hmul := PCMonomial.mem_factorPairs_iff.mp hp
    by_cases h1 : p.1 = m₁
    · have h2 : p.2 ≠ m₂ := fun h2 ↦ hn (by rw [← hmul, h1, h2])
      rw [monomial_coeff_of_ne _ h2, mul_zero]
    · rw [monomial_coeff_of_ne _ h1, zero_mul]

/-- Embed a monomial `m : PCMonomial A` as the unit-coefficient series `toMonomialSeries m`. -/
noncomputable def toMonomialSeries (m : PCMonomial A) : PCSeries A := monomial m 1

theorem toMonomialSeries_def (m : PCMonomial A) : toMonomialSeries m = monomial m 1 := rfl
@[simp] theorem toMonomialSeries_coeff_self (m : PCMonomial A) :
    (toMonomialSeries m).coeff m = 1 := monomial_coeff_self m 1
@[simp] theorem toMonomialSeries_coeff_of_ne {m n : PCMonomial A} (h : n ≠ m) :
    (toMonomialSeries m).coeff n = 0 := monomial_coeff_of_ne 1 h
@[simp] theorem toMonomialSeries_one : toMonomialSeries (1 : PCMonomial A) = 1 := by
  ext m; by_cases hm : m = 1 <;> simp [hm]
@[simp] theorem toMonomialSeries_mul (m₁ m₂ : PCMonomial A) :
    toMonomialSeries m₁ * toMonomialSeries m₂ = toMonomialSeries (m₁ * m₂) := by
  simp [toMonomialSeries]

theorem toMonomialSeries_var_mul_comm {a b : A} {i j : ℕ} (hij : i ≠ j) :
    toMonomialSeries (PCMonomial.var a i) * toMonomialSeries (PCMonomial.var b j) =
      toMonomialSeries (PCMonomial.var b j) * toMonomialSeries (PCMonomial.var a i) := by
  rw [toMonomialSeries_mul, toMonomialSeries_mul, PCMonomial.var_mul_var_comm hij]

theorem toMonomialSeries_var_mul_ne {a b : A} (hab : a ≠ b) (i : ℕ) :
    toMonomialSeries (PCMonomial.var a i) * toMonomialSeries (PCMonomial.var b i) ≠
      toMonomialSeries (PCMonomial.var b i) * toMonomialSeries (PCMonomial.var a i) := by
  intro h
  rw [toMonomialSeries_mul, toMonomialSeries_mul] at h
  have hc := congrArg (fun f : PCSeries A ↦ f.coeff (PCMonomial.var a i * PCMonomial.var b i)) h
  rw [toMonomialSeries_coeff_self,
    toMonomialSeries_coeff_of_ne (PCMonomial.var_mul_var_ne hab i)] at hc
  norm_num at hc

/-! #### Index Permutation Action `renameSeries` -/

private lemma sum_factorPairs_hom_bij (φ : PCMonomial A →* PCMonomial A)
    (hinj : Function.Injective φ)
    (hlift : ∀ m m₁ m₂, m₁ * m₂ = φ m → ∃ m₁' m₂', φ m₁' = m₁ ∧ φ m₂' = m₂ ∧ m₁' * m₂' = m)
    (f g : PCSeries A) (m : PCMonomial A) :
    ∑ p ∈ PCMonomial.factorPairs (φ m), f.coeff p.1 * g.coeff p.2 =
      ∑ q ∈ PCMonomial.factorPairs m, f.coeff (φ q.1) * g.coeff (φ q.2) := by
  symm
  refine Finset.sum_bij (fun q _ ↦ (φ q.1, φ q.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq; rw [PCMonomial.mem_factorPairs_iff] at hq ⊢; rw [← map_mul, hq]
  · intro _ _ _ _ heq; exact Prod.ext (hinj (congrArg Prod.fst heq)) (hinj (congrArg Prod.snd heq))
  · intro p hp
    rw [PCMonomial.mem_factorPairs_iff] at hp
    obtain ⟨m₁', m₂', h1, h2, hmul⟩ := hlift m p.1 p.2 hp
    exact ⟨(m₁', m₂'), PCMonomial.mem_factorPairs_iff.mpr hmul, Prod.ext h1 h2⟩

/-- The `ℚ`-algebra automorphism of `PCSeries A` induced by a permutation `σ : Equiv.Perm ℕ` of
the second indices. -/
def renameSeries (σ : Equiv.Perm ℕ) : PCSeries A ≃ₐ[ℚ] PCSeries A where
  toFun f := ⟨fun m ↦ f.coeff (PCMonomial.renameMonomial σ⁻¹ m), by
    obtain ⟨N, hN⟩ := f.bdd; exact ⟨N, fun m hm ↦ hN _ (by simpa using hm)⟩⟩
  invFun f := ⟨fun m ↦ f.coeff (PCMonomial.renameMonomial σ m), by
    obtain ⟨N, hN⟩ := f.bdd; exact ⟨N, fun m hm ↦ hN _ (by simpa using hm)⟩⟩
  left_inv f := by
    ext m
    change f.coeff (PCMonomial.renameMonomial σ⁻¹ (PCMonomial.renameMonomial σ m)) = f.coeff m
    rw [PCMonomial.renameMonomial_symm_apply]
  right_inv f := by
    ext m
    change f.coeff (PCMonomial.renameMonomial σ (PCMonomial.renameMonomial σ⁻¹ m)) = f.coeff m
    rw [PCMonomial.renameMonomial_apply_symm]
  map_mul' f g := by
    ext m; dsimp only; rw [mul_coeff, mul_coeff]
    exact sum_factorPairs_hom_bij (PCMonomial.renameMonomial σ⁻¹)
      (PCMonomial.renameMonomial_injective σ⁻¹)
      (fun n p₁ p₂ hp ↦ ⟨PCMonomial.renameMonomial σ p₁, PCMonomial.renameMonomial σ p₂,
        PCMonomial.renameMonomial_symm_apply σ p₁, PCMonomial.renameMonomial_symm_apply σ p₂,
        by rw [← map_mul, hp, PCMonomial.renameMonomial_apply_symm]⟩) f g m
  map_add' _ _ := by ext; rfl
  commutes' q := by
    ext m; dsimp only
    by_cases hm : m = 1
    · subst hm; simp
    · have hne : PCMonomial.renameMonomial σ⁻¹ m ≠ 1 := fun h ↦
        hm (PCMonomial.renameMonomial_injective σ⁻¹ (h.trans (map_one _).symm))
      rw [algebraMap_coeff_of_ne q hne, algebraMap_coeff_of_ne q hm]

@[simp] theorem renameSeries_apply_coeff (σ : Equiv.Perm ℕ) (f : PCSeries A) (m : PCMonomial A) :
    (renameSeries σ f).coeff m = f.coeff (PCMonomial.renameMonomial σ⁻¹ m) := rfl

@[simp]
theorem renameSeries_toMonomialSeries (σ : Equiv.Perm ℕ) (m : PCMonomial A) :
    renameSeries σ (toMonomialSeries m) = toMonomialSeries (PCMonomial.renameMonomial σ m) := by
  ext n; rw [renameSeries_apply_coeff]
  by_cases hn : n = PCMonomial.renameMonomial σ m
  · subst hn; simp [PCMonomial.renameMonomial_symm_apply]
  · have hne : PCMonomial.renameMonomial σ⁻¹ n ≠ m := fun h ↦
      hn (by simpa [PCMonomial.renameMonomial_apply_symm] using
        congrArg (PCMonomial.renameMonomial σ) h)
    rw [toMonomialSeries_coeff_of_ne hne, toMonomialSeries_coeff_of_ne hn]

theorem renameSeries_mul (σ : Equiv.Perm ℕ) (f g : PCSeries A) :
    renameSeries σ (f * g) = renameSeries σ f * renameSeries σ g := map_mul (renameSeries σ) f g

@[simp] theorem renameSeries_id (f : PCSeries A) : renameSeries 1 f = f := by ext m; simp
@[simp] theorem renameSeries_comp (σ τ : Equiv.Perm ℕ) (f : PCSeries A) :
    renameSeries (σ * τ) f = renameSeries σ (renameSeries τ f) := by ext m; simp [mul_inv_rev]

theorem renameSeries_eq_self_iff [LinearOrder A] (f : PCSeries A) :
    (∀ σ : Equiv.Perm ℕ, renameSeries σ f = f) ↔
      (∀ m₁ m₂ : PCMonomial A, m₁.toSentence.sort = m₂.toSentence.sort →
        f.coeff m₁ = f.coeff m₂) := by
  refine ⟨fun h m₁ m₂ hsort ↦ ?_, fun h σ ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := PCMonomial.exists_perm_renameMonomial_eq_of_sort_eq hsort
    have hinv : PCMonomial.renameMonomial σ⁻¹ m₂ = m₁ := by
      rw [← hσ, PCMonomial.renameMonomial_symm_apply]
    have hc := congrArg (fun g : PCSeries A ↦ g.coeff m₂) (h σ)
    rw [renameSeries_apply_coeff, hinv] at hc; exact hc
  · ext m; rw [renameSeries_apply_coeff]
    exact h _ m (PCMonomial.sort_toSentence_renameMonomial σ⁻¹ m)

/-! #### Order-Embedding Pullback `pullbackSeries` -/

/-- The `ℚ`-algebra endomorphism of `PCSeries A` pulling back along an order embedding
`φ : ℕ ↪o ℕ`, extracting the coefficients of monomials supported in `Set.range φ`. -/
noncomputable def pullbackSeries (φ : ℕ ↪o ℕ) : PCSeries A →ₐ[ℚ] PCSeries A where
  toFun f :=
    { coeff := fun m ↦ f.coeff (PCMonomial.mapOrderEmb φ m)
      bdd := by obtain ⟨N, hN⟩ := f.bdd; exact ⟨N, fun m hm ↦ hN _ (by simpa using hm)⟩ }
  map_one' := by
    ext m; dsimp only
    by_cases hm : m = 1
    · subst hm; simp
    · have hne : PCMonomial.mapOrderEmb φ m ≠ 1 := fun h ↦
        hm (PCMonomial.mapOrderEmb_injective φ (h.trans (map_one _).symm))
      rw [one_coeff_of_ne hne, one_coeff_of_ne hm]
  map_mul' f g := by
    ext m; dsimp only; rw [mul_coeff, mul_coeff]
    exact sum_factorPairs_hom_bij (PCMonomial.mapOrderEmb φ) (PCMonomial.mapOrderEmb_injective φ)
      (fun _ _ _ hp ↦ PCMonomial.exists_mul_eq_of_mul_eq_mapOrderEmb φ hp) f g m
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' q := by
    ext m; dsimp only
    by_cases hm : m = 1
    · subst hm; simp
    · have hne : PCMonomial.mapOrderEmb φ m ≠ 1 := fun h ↦
        hm (PCMonomial.mapOrderEmb_injective φ (h.trans (map_one _).symm))
      rw [algebraMap_coeff_of_ne q hne, algebraMap_coeff_of_ne q hm]

@[simp] theorem pullbackSeries_apply_coeff (φ : ℕ ↪o ℕ) (f : PCSeries A) (m : PCMonomial A) :
    (pullbackSeries φ f).coeff m = f.coeff (PCMonomial.mapOrderEmb φ m) := rfl
@[simp] theorem pullbackSeries_id (f : PCSeries A) :
    pullbackSeries (OrderEmbedding.id ℕ) f = f := by ext m; simp
@[simp] theorem pullbackSeries_comp (φ ψ : ℕ ↪o ℕ) (f : PCSeries A) :
    pullbackSeries (φ.comp ψ) f = pullbackSeries φ (pullbackSeries ψ f) := by
  ext m; simp [PCMonomial.mapOrderEmb_comp]

theorem pullbackSeries_eq_self_iff (f : PCSeries A) :
    (∀ φ : ℕ ↪o ℕ, pullbackSeries φ f = f) ↔
      (∀ m₁ m₂ : PCMonomial A, m₁.toSentence = m₂.toSentence → f.coeff m₁ = f.coeff m₂) := by
  refine ⟨fun h m₁ m₂ hsent ↦ ?_, fun h φ ↦ ?_⟩
  · let I := m₁.toSentence
    obtain ⟨j₁, hj₁, hm₁⟩ :=
      PCMonomial.toSentence_eq_iff_exists_ofStrictInc.mp (rfl : m₁.toSentence = I)
    obtain ⟨j₂, hj₂, hm₂⟩ := PCMonomial.toSentence_eq_iff_exists_ofStrictInc.mp hsent.symm
    obtain ⟨φ₁, hφ₁⟩ := PCMonomial.exists_orderEmb_mapOrderEmb_stdMonomial hj₁
    obtain ⟨φ₂, hφ₂⟩ := PCMonomial.exists_orderEmb_mapOrderEmb_stdMonomial hj₂
    have h1 : f.coeff m₁ = f.coeff (PCMonomial.stdMonomial I) := by
      rw [hm₁, ← hφ₁, ← pullbackSeries_apply_coeff, h φ₁]
    have h2 : f.coeff m₂ = f.coeff (PCMonomial.stdMonomial I) := by
      rw [hm₂, ← hφ₂, ← pullbackSeries_apply_coeff, h φ₂]
    exact h1.trans h2.symm
  · ext m; rw [pullbackSeries_apply_coeff]; exact h _ m (PCMonomial.toSentence_mapOrderEmb φ m)

/-! #### Uncoloring Homomorphism -/

/-- The uncoloring `ℚ`-algebra homomorphism `PCSeries A →ₐ[ℚ] PCSeries Unit`, summing
coefficients over all colored lifts of each uncolored monomial. -/
def uncolorPCSeries [Fintype A] : PCSeries A →ₐ[ℚ] PCSeries Unit where
  toFun f :=
    { coeff := fun m' ↦ ∑ m ∈ PCMonomial.uncolorFibers m', f.coeff m
      bdd := by
        obtain ⟨N, hN⟩ := f.bdd
        refine ⟨N, fun m' hm' ↦ Finset.sum_eq_zero fun m hm ↦ ?_⟩
        rw [PCMonomial.mem_uncolorFibers_iff] at hm
        have hsz : m.size = m'.size := by
          rw [← hm, PCMonomial.uncolorUnit, PCMonomial.size_uncolorMonomial]
        exact hN m (hsz ▸ hm') }
  map_one' := by
    ext m'; dsimp only
    by_cases hm' : m' = 1
    · subst hm'; rw [one_coeff_one, Finset.sum_eq_single 1]
      · exact one_coeff_one
      · intro _ _ hne; exact one_coeff_of_ne hne
      · intro h; exact absurd (PCMonomial.mem_uncolorFibers_iff.mpr (map_one _)) h
    · rw [one_coeff_of_ne hm']
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [PCMonomial.mem_uncolorFibers_iff] at hm
      exact one_coeff_of_ne fun h ↦ by rw [h, map_one] at hm; exact hm' hm.symm
  map_mul' f g := by
    ext m'; dsimp only; rw [mul_coeff]
    simp_rw [mul_coeff, Finset.sum_mul, Finset.mul_sum]
    trans ∑ x ∈ (PCMonomial.uncolorFibers m').sigma (fun m ↦ PCMonomial.factorPairs m),
        f.coeff x.2.1 * g.coeff x.2.2
    · rw [Finset.sum_sigma']
    symm
    trans ∑ q ∈ PCMonomial.factorPairs m',
        ∑ z ∈ PCMonomial.uncolorFibers q.1 ×ˢ PCMonomial.uncolorFibers q.2,
          f.coeff z.1 * g.coeff z.2
    · apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_product]
    trans ∑ y ∈ (PCMonomial.factorPairs m').sigma
        (fun q ↦ PCMonomial.uncolorFibers q.1 ×ˢ PCMonomial.uncolorFibers q.2),
        f.coeff y.2.1 * g.coeff y.2.2
    · rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ ↦ ⟨(PCMonomial.uncolorUnit x.2.1,
        PCMonomial.uncolorUnit x.2.2), (x.2.1, x.2.2)⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      rw [Finset.mem_sigma, PCMonomial.mem_uncolorFibers_iff,
        PCMonomial.mem_factorPairs_iff] at hx
      rw [Finset.mem_sigma, PCMonomial.mem_factorPairs_iff, Finset.mem_product,
        PCMonomial.mem_uncolorFibers_iff, PCMonomial.mem_uncolorFibers_iff]
      exact ⟨by rw [← map_mul, hx.2, hx.1], rfl, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, PCMonomial.mem_uncolorFibers_iff,
        PCMonomial.mem_factorPairs_iff] at hx₁ hx₂
      have h1 : x₁.2.1 = x₂.2.1 := congrArg (fun y ↦ y.2.1) heq
      have h2 : x₁.2.2 = x₂.2.2 := congrArg (fun y ↦ y.2.2) heq
      exact Sigma.ext (by rw [← hx₁.2, ← hx₂.2, h1, h2]) (heq_of_eq (Prod.ext h1 h2))
    · intro y hy
      rw [Finset.mem_sigma, PCMonomial.mem_factorPairs_iff, Finset.mem_product,
        PCMonomial.mem_uncolorFibers_iff, PCMonomial.mem_uncolorFibers_iff] at hy
      refine ⟨⟨y.2.1 * y.2.2, (y.2.1, y.2.2)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, PCMonomial.mem_uncolorFibers_iff, PCMonomial.mem_factorPairs_iff]
        exact ⟨by rw [map_mul, hy.2.1, hy.2.2, hy.1], rfl⟩
      · exact Sigma.ext (Prod.ext hy.2.1 hy.2.2) (heq_of_eq rfl)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [Finset.sum_add_distrib]
  commutes' q := by
    ext m'; dsimp only
    by_cases hm' : m' = 1
    · subst hm'; rw [algebraMap_coeff_one, Finset.sum_eq_single 1]
      · exact algebraMap_coeff_one q
      · intro _ _ hne; exact algebraMap_coeff_of_ne q hne
      · intro h; exact absurd (PCMonomial.mem_uncolorFibers_iff.mpr (map_one _)) h
    · rw [algebraMap_coeff_of_ne q hm']
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [PCMonomial.mem_uncolorFibers_iff] at hm
      exact algebraMap_coeff_of_ne q fun h ↦ by rw [h, map_one] at hm; exact hm' hm.symm

@[simp]
theorem uncolorPCSeries_apply_coeff [Fintype A] (f : PCSeries A) (m' : PCMonomial Unit) :
    (uncolorPCSeries f).coeff m' = ∑ m ∈ PCMonomial.uncolorFibers m', f.coeff m := rfl

@[simp]
theorem uncolorPCSeries_toMonomialSeries [Fintype A] (m : PCMonomial A) :
    uncolorPCSeries (toMonomialSeries m) = toMonomialSeries (PCMonomial.uncolorUnit m) := by
  ext m'; rw [uncolorPCSeries_apply_coeff]
  by_cases hm' : m' = PCMonomial.uncolorUnit m
  · subst hm'; rw [toMonomialSeries_coeff_self, Finset.sum_eq_single m]
    · exact toMonomialSeries_coeff_self m
    · intro _ _ hne; exact toMonomialSeries_coeff_of_ne hne
    · intro h; exact absurd (PCMonomial.mem_uncolorFibers_iff.mpr rfl) h
  · rw [toMonomialSeries_coeff_of_ne hm']
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [PCMonomial.mem_uncolorFibers_iff] at hn
    exact toMonomialSeries_coeff_of_ne fun h ↦ hm' (h ▸ hn.symm)

theorem uncolorPCSeries_renameSeries [Fintype A] (σ : Equiv.Perm ℕ) (f : PCSeries A) :
    uncolorPCSeries (renameSeries σ f) = renameSeries σ (uncolorPCSeries f) := by
  ext m'
  simp only [uncolorPCSeries_apply_coeff, renameSeries_apply_coeff]
  refine Finset.sum_bij (fun m _ ↦ PCMonomial.renameMonomial σ⁻¹ m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    rw [PCMonomial.mem_uncolorFibers_iff] at hm ⊢
    change PCMonomial.uncolorMonomial _ (PCMonomial.renameMonomial σ⁻¹ m) = _
    rw [PCMonomial.uncolorMonomial_renameMonomial]
    exact congrArg (PCMonomial.renameMonomial σ⁻¹) hm
  · intro _ _ _ _ h; exact PCMonomial.renameMonomial_injective σ⁻¹ h
  · intro n hn
    rw [PCMonomial.mem_uncolorFibers_iff] at hn
    refine ⟨PCMonomial.renameMonomial σ n, ?_, PCMonomial.renameMonomial_symm_apply σ n⟩
    rw [PCMonomial.mem_uncolorFibers_iff]
    change PCMonomial.uncolorMonomial _ (PCMonomial.renameMonomial σ n) = m'
    rw [PCMonomial.uncolorMonomial_renameMonomial]
    have hc : PCMonomial.renameMonomial σ (PCMonomial.uncolorUnit n) = m' := by
      rw [hn, PCMonomial.renameMonomial_apply_symm]
    exact hc

theorem uncolorPCSeries_pullbackSeries [Fintype A] (φ : ℕ ↪o ℕ) (f : PCSeries A) :
    uncolorPCSeries (pullbackSeries φ f) = pullbackSeries φ (uncolorPCSeries f) := by
  ext m'
  simp only [uncolorPCSeries_apply_coeff, pullbackSeries_apply_coeff]
  refine Finset.sum_bij (fun m _ ↦ PCMonomial.mapOrderEmb φ m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    rw [PCMonomial.mem_uncolorFibers_iff] at hm ⊢
    change PCMonomial.uncolorMonomial _ (PCMonomial.mapOrderEmb φ m) = _
    rw [PCMonomial.uncolorMonomial_mapOrderEmb]
    exact congrArg (PCMonomial.mapOrderEmb φ) hm
  · intro _ _ _ _ h; exact PCMonomial.mapOrderEmb_injective φ h
  · intro n hn
    rw [PCMonomial.mem_uncolorFibers_iff] at hn
    have hnil : ∀ k, k ∉ m'.support → n.wordAt (φ k) = [] := fun k hk ↦ by
      have hw := congrArg (fun u : PCMonomial Unit ↦ (u.wordAt (φ k)).length) hn
      simp only [PCMonomial.uncolorUnit, PCMonomial.uncolorMonomial_wordAt, List.length_map,
        PCMonomial.mapOrderEmb_wordAt_apply, PCMonomial.wordAt_eq_nil_of_notMem hk,
        List.length_nil] at hw
      exact List.length_eq_zero_iff.mp hw
    let m := PCMonomial.ofSupportSubset m'.support (fun k ↦ n.wordAt (φ k)) hnil
    have hm_eq : PCMonomial.mapOrderEmb φ m = n := by
      refine PCMonomial.ext_wordAt fun j ↦ ?_
      by_cases hj : ∃ k, φ k = j
      · rcases hj with ⟨k, rfl⟩; simp [m]
      · have hw := congrArg (fun u : PCMonomial Unit ↦ (u.wordAt j).length) hn
        simp only [PCMonomial.uncolorUnit, PCMonomial.uncolorMonomial_wordAt, List.length_map,
          PCMonomial.mapOrderEmb_wordAt_of_notMem_range φ m' hj, List.length_nil] at hw
        rw [PCMonomial.mapOrderEmb_wordAt_of_notMem_range φ m hj,
          (List.length_eq_zero_iff.mp hw).symm]
    refine ⟨m, ?_, hm_eq⟩
    rw [PCMonomial.mem_uncolorFibers_iff]
    apply PCMonomial.mapOrderEmb_injective φ
    change PCMonomial.mapOrderEmb φ (PCMonomial.uncolorMonomial _ m) = _
    rw [← PCMonomial.uncolorMonomial_mapOrderEmb, hm_eq]
    exact hn

end PCSeries

end PCSeriesSection

end Papers.arxiv_2412_11013

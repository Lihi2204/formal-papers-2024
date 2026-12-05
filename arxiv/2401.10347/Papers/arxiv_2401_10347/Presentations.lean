module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import PaperLib.Dynamics.SymbolicDynamics.FactorEntropy
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.DiscreteQuotient
public import TauCeti.Computability.Primrec.FiniteSet

import Mathlib.GroupTheory.Finiteness

/-!
# Generating Alphabets, Pattern Presentations, and SFT Presentations

Formalizes the syntactic preliminaries of `arXiv:2401.10347` (Section 2, `main.tex:126-151`):
discrete finite alphabets `Alphabet A` over `A ⊂ ℕ`, word evaluation
`evalWord gen : FreeMonoid ι →* G` from finite symmetric generating sets, `PatternPresentation ι`,
`SFTPresentation ι`, and their constructive `Primcodable` / `Primrec` interfaces via binary
finite-set codes.

## Main declarations

* `Papers.arxiv_2401_10347.Alphabet`: finite discrete alphabet carrier for `A : Finset ℕ`.
* `Papers.arxiv_2401_10347.evalWord`, `evalWord_surjective`,
  `exists_symmetric_fin_generating_map`: word evaluation from a generating map `gen : ι → G`.
* `Papers.arxiv_2401_10347.PatternPresentation`: finite patterns `W → ℕ` on `FreeMonoid ι`, with
  `occursIn`, `toList`, `ofList`, `allPatterns`, and `Primcodable` / `Primrec` API.
* `Papers.arxiv_2401_10347.SFTPresentation`: pairs `(A, ℱ)` with `alphabetList`,
  `forbiddenList`, `ofLists`, and `Primcodable` / `Primrec` API.

## Source correspondence

* `main.tex` (`arXiv:2401.10347`, lines 126–141): preliminaries
  on finite symmetric generating sets, word evaluation `w ↦ \underline{w}`, pattern presentations,
  and SFT presentations `(A, ℱ)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open SymbolicDynamics.FullShift

/-- Scoped decidable equality on `FreeMonoid α` via `toList`. -/
scoped instance instDecidableEqFreeMonoid {α : Type*} [DecidableEq α] :
    DecidableEq (FreeMonoid α) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.toList = w₂.toList) FreeMonoid.ext_iff.symm

/-- Scoped boolean equality on `FreeMonoid α`. -/
scoped instance instBEqFreeMonoid {α : Type*} [DecidableEq α] : BEq (FreeMonoid α) :=
  instBEqOfDecidableEq

/-! ### 1. Finite discrete alphabet carrier `Alphabet A` -/

/-- Element of a finite discrete alphabet `A ⊂ ℕ`. -/
@[ext]
structure Alphabet (A : Finset ℕ) where
  /-- Natural-number symbol label in `A`. -/
  val : ℕ
  /-- Membership witness in `A`. -/
  mem : val ∈ A
deriving DecidableEq

/-- Canonical equivalence between `Alphabet A` and `{a : ℕ // a ∈ A}`. -/
def alphabetEquivSubtype (A : Finset ℕ) : Alphabet A ≃ {a : ℕ // a ∈ A} where
  toFun a := ⟨a.val, a.mem⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem alphabetEquivSubtype_apply (A : Finset ℕ) (a : Alphabet A) :
    alphabetEquivSubtype A a = ⟨a.val, a.mem⟩ := by rfl

@[simp]
theorem alphabetEquivSubtype_symm_apply (A : Finset ℕ) (a : {n : ℕ // n ∈ A}) :
    (alphabetEquivSubtype A).symm a = ⟨a.1, a.2⟩ := by rfl

instance instTopologicalSpaceAlphabet (A : Finset ℕ) : TopologicalSpace (Alphabet A) := ⊥

instance instDiscreteTopologyAlphabet (A : Finset ℕ) : DiscreteTopology (Alphabet A) := ⟨rfl⟩

instance instFintypeAlphabet (A : Finset ℕ) : Fintype (Alphabet A) :=
  Fintype.ofEquiv {a : ℕ // a ∈ A} (alphabetEquivSubtype A).symm

@[simp]
theorem card_alphabet (A : Finset ℕ) : Fintype.card (Alphabet A) = A.card := by
  rw [Fintype.card_congr (alphabetEquivSubtype A), Fintype.card_coe]

theorem nonempty_alphabet_iff {A : Finset ℕ} : Nonempty (Alphabet A) ↔ A.Nonempty :=
  ⟨fun ⟨a⟩ ↦ ⟨a.val, a.mem⟩, fun ⟨a, ha⟩ ↦ ⟨⟨a, ha⟩⟩⟩

/-! ### 2. Generating alphabets and word evaluation -/

section GeneratingWords

/-- Group homomorphism evaluating words in `FreeMonoid ι` along a generator map `gen : ι → G`. -/
def evalWord {G : Type*} {ι : Type*} [Group G] (gen : ι → G) : FreeMonoid ι →* G :=
  FreeMonoid.lift gen

theorem evalWord_def {G : Type*} {ι : Type*} [Group G] (gen : ι → G) :
    evalWord gen = FreeMonoid.lift gen := by rfl

@[simp]
theorem evalWord_one {G : Type*} {ι : Type*} [Group G] (gen : ι → G) :
    evalWord gen 1 = 1 := map_one (evalWord gen)

@[simp]
theorem evalWord_of {G : Type*} {ι : Type*} [Group G] (gen : ι → G) (i : ι) :
    evalWord gen (FreeMonoid.of i) = gen i := by
  simp [evalWord]

@[simp]
theorem evalWord_mul {G : Type*} {ι : Type*} [Group G] (gen : ι → G) (u v : FreeMonoid ι) :
    evalWord gen (u * v) = evalWord gen u * evalWord gen v :=
  map_mul (evalWord gen) u v

private lemma exists_evalWord_inv {G : Type*} {ι : Type*} [Group G] {gen : ι → G}
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen)) (w : FreeMonoid ι) :
    ∃ w' : FreeMonoid ι, evalWord gen w' = (evalWord gen w)⁻¹ := by
  rcases w with ⟨l⟩
  induction l with
  | nil => exact ⟨1, by simp [FreeMonoid.ofList_nil]⟩
  | cons i tl ih =>
    rcases ih with ⟨w', hw'⟩
    have hinv : (gen i)⁻¹ ∈ Set.range gen := hgen.inv_mem (Set.mem_range_self i)
    rcases hinv with ⟨j, hj⟩
    refine ⟨w' * FreeMonoid.of j, ?_⟩
    rw [show (⟨i :: tl⟩ : FreeMonoid ι) = FreeMonoid.of i * ⟨tl⟩ from rfl]
    rw [evalWord_mul, evalWord_of, hw', hj, evalWord_mul, evalWord_of, mul_inv_rev]

/-- If `Set.range gen` is a symmetric generating set for `G`, then `evalWord gen` is surjective. -/
theorem evalWord_surjective {G : Type*} {ι : Type*} [Group G] {gen : ι → G}
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen)) :
    Function.Surjective (evalWord gen) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range gen) := hgen.closure_eq_top ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact ⟨FreeMonoid.of i, evalWord_of gen i⟩
  | one => exact ⟨1, evalWord_one gen⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, rfl⟩
    rcases ih₂ with ⟨w₂, rfl⟩
    exact ⟨w₁ * w₂, evalWord_mul gen w₁ w₂⟩
  | inv _ _ ih =>
    rcases ih with ⟨w, rfl⟩
    exact exists_evalWord_inv hgen w

/-- Every finitely generated group admits a finite-index symmetric generating map `Fin k → G`. -/
theorem exists_symmetric_fin_generating_map (G : Type*) [Group G] [Group.FG G] :
    ∃ (k : ℕ) (gen : Fin k → G), Group.IsSymmetricGeneratingSet (Set.range gen) := by
  classical
  obtain ⟨S, hS⟩ := ‹Group.FG G›.out
  let S' : Finset G := S ∪ S.image (·⁻¹)
  let e := S'.equivFin
  refine ⟨S'.card, fun i ↦ (e.symm i).1, ?_⟩
  have hrange : Set.range (fun i : Fin S'.card ↦ (e.symm i).1) = (S' : Set G) := by
    ext g
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hg ↦ ⟨e ⟨g, hg⟩, by simp⟩⟩
  rw [hrange]
  refine ⟨?_, ?_⟩
  · ext g
    simp only [Set.mem_inv, Finset.mem_coe, S', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hg | ⟨x, hx, hxq⟩)
      · exact .inr ⟨g⁻¹, hg, inv_inv g⟩
      · exact .inl (by rw [← inv_inj.mp hxq]; exact hx)
    · rintro (hg | ⟨x, hx, rfl⟩)
      · exact .inr ⟨g, hg, rfl⟩
      · exact .inl (by simpa using hx)
  · rw [eq_top_iff]
    intro g _
    have hmem : g ∈ Subsemigroup.closure (S : Set G) := hS ▸ Subsemigroup.mem_top g
    have hsub : Subsemigroup.closure (S : Set G) ≤ (Subgroup.closure (S' : Set G)).toSubsemigroup :=
      Subsemigroup.closure_le.mpr fun s hs ↦
        Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ hs))
    exact hsub hmem

end GeneratingWords

/-! ### 3. Binary finite-set encoding helpers -/

section FinsetEncoding

private def finsetToCode {α : Type} [Primcodable α] (s : Finset α) : ℕ :=
  Finset.equivBitIndices.symm (s.image Encodable.encode)

private def listOfCode {α : Type} [Primcodable α] (n : ℕ) : List α :=
  n.bitIndices.filterMap (Encodable.decode₂ α)

private lemma nodup_listOfCode {α : Type} [Primcodable α] (n : ℕ) :
    (listOfCode (α := α) n).Nodup := by
  refine Nat.bitIndices_nodup.filterMap fun k₁ k₂ a ha₁ ha₂ ↦ ?_
  have h₁ : Encodable.encode a = k₁ := Encodable.mem_decode₂.mp ha₁
  have h₂ : Encodable.encode a = k₂ := Encodable.mem_decode₂.mp ha₂
  exact h₁.symm.trans h₂

private lemma mem_listOfCode_iff {α : Type} [Primcodable α] {n : ℕ} {a : α} :
    a ∈ listOfCode n ↔ Encodable.encode a ∈ Finset.equivBitIndices n := by
  simp only [listOfCode, List.mem_filterMap, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices, Encodable.decode₂_eq_some]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨Encodable.encode a, h, rfl⟩

private lemma listOfCode_finsetToCode_toFinset {α : Type} [Primcodable α] [DecidableEq α]
    (s : Finset α) : (listOfCode (finsetToCode s)).toFinset = s := by
  ext a
  simp only [List.mem_toFinset, mem_listOfCode_iff, finsetToCode,
    Finset.equivBitIndices.apply_symm_apply, Finset.mem_image]
  exact ⟨fun ⟨b, hb, hab⟩ ↦ Encodable.encode_injective hab ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma finsetToCode_listOfCode {α : Type} [Primcodable α] [DecidableEq α] {n : ℕ}
    (hn : ∀ k ∈ n.bitIndices, k ∈ Set.range (Encodable.encode : α → ℕ)) :
    finsetToCode (listOfCode (α := α) n).toFinset = n := by
  apply Finset.equivBitIndices.injective
  simp only [finsetToCode, Finset.equivBitIndices.apply_symm_apply]
  ext k
  simp only [Finset.mem_image, List.mem_toFinset, mem_listOfCode_iff, Finset.equivBitIndices_apply,
    Nat.mem_bitIndices]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hk
    obtain ⟨a, rfl⟩ := hn k (Nat.mem_bitIndices.mpr hk)
    exact ⟨a, hk, rfl⟩

private lemma mem_listOfCode_finsetToCode {α : Type} [Primcodable α] {s : Finset α} {a : α} :
    a ∈ listOfCode (finsetToCode s) ↔ a ∈ s := by
  classical
  rw [← List.mem_toFinset, listOfCode_finsetToCode_toFinset]

private lemma primrec_listOfCode {α : Type} [Primcodable α] :
    Primrec (listOfCode (α := α)) :=
  Primrec.listFilterMap Primrec.nat_bitIndices (Primrec.decode₂.comp Primrec.snd).to₂

private lemma primrecPred_validFinsetCode {α : Type} [Primcodable α] :
    PrimrecPred (fun n : ℕ ↦ ∀ k ∈ n.bitIndices, k ∈ Set.range (Encodable.encode : α → ℕ)) :=
  (PrimrecPred.forall_mem_list Primcodable.mem_range_encode).comp Primrec.nat_bitIndices

end FinsetEncoding

/-! ### 4. Pattern presentations and their `Primcodable` / `Primrec` API -/

/-- A finite pattern presentation `p : W → ℕ` on a finite set of generator words `W ⊂ S*`,
normalized to `0` outside `support`. -/
@[ext]
structure PatternPresentation (ι : Type) [DecidableEq ι] where
  /-- Finite support `W ⊂ FreeMonoid ι`. -/
  support : Finset (FreeMonoid ι)
  /-- Symbol assignment `W → ℕ`. -/
  config : FreeMonoid ι → ℕ
  /-- Canonical default value `0` outside `support`. -/
  default_outside : ∀ w ∉ support, config w = 0

namespace PatternPresentation

section Core

variable {ι : Type} [DecidableEq ι]

instance instDecidableEq : DecidableEq (PatternPresentation ι) := fun p q ↦
  let h : p = q ↔ p.support = q.support ∧ ∀ w ∈ p.support, p.config w = q.config w :=
    ⟨fun heq ↦ heq ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hs, hc⟩ ↦ by
      ext w
      · rw [hs]
      · by_cases hw : w ∈ p.support
        · exact hc w hw
        · exact (p.default_outside w hw).trans (q.default_outside w (hs ▸ hw)).symm⟩
  decidable_of_iff (p.support = q.support ∧ ∀ w ∈ p.support, p.config w = q.config w) h.symm

/-- `p.occursIn gen x g` holds when `x (g * evalWord gen w) = p.config w` for all
`w ∈ p.support`. -/
def occursIn {G : Type*} [Group G] (gen : ι → G) (p : PatternPresentation ι)
    (x : G → ℕ) (g : G) : Prop :=
  ∀ w ∈ p.support, x (g * evalWord gen w) = p.config w

theorem occursIn_def {G : Type*} [Group G] (gen : ι → G) (p : PatternPresentation ι)
    (x : G → ℕ) (g : G) :
    p.occursIn gen x g = ∀ w ∈ p.support, x (g * evalWord gen w) = p.config w := by rfl

@[simp]
theorem occursIn_iff {G : Type*} [Group G] {gen : ι → G} {p : PatternPresentation ι}
    {x : G → ℕ} {g : G} :
    p.occursIn gen x g ↔ ∀ w ∈ p.support, x (g * evalWord gen w) = p.config w := Iff.rfl

/-- The empty-support pattern presentation. -/
def empty : PatternPresentation ι where
  support := ∅
  config _ := 0
  default_outside _ _ := rfl

@[simp]
theorem empty_support : (empty : PatternPresentation ι).support = ∅ := by rfl

@[simp]
theorem empty_config (w : FreeMonoid ι) : (empty : PatternPresentation ι).config w = 0 := by rfl

/-- Single-entry pattern presentation assigning `a` at word `w` and `0` elsewhere. -/
def singleton (w : FreeMonoid ι) (a : ℕ) : PatternPresentation ι where
  support := {w}
  config u := if u = w then a else 0
  default_outside u hu := by
    have hne : u ≠ w := Finset.notMem_singleton.mp hu
    simp [hne]

@[simp]
theorem singleton_support (w : FreeMonoid ι) (a : ℕ) :
    (singleton w a).support = {w} := by rfl

@[simp]
theorem singleton_config_self (w : FreeMonoid ι) (a : ℕ) :
    (singleton w a).config w = a := by simp [singleton]

theorem occursIn_singleton {G : Type*} [Group G] (gen : ι → G) (w : FreeMonoid ι) (a : ℕ)
    (x : G → ℕ) (g : G) :
    (singleton w a).occursIn gen x g ↔ x (g * evalWord gen w) = a := by
  simp [occursIn_iff]

/-- Insert `(w, a)` into `p`, overriding any prior value at `w`. -/
def insert (p : PatternPresentation ι) (w : FreeMonoid ι) (a : ℕ) : PatternPresentation ι where
  support := Insert.insert w p.support
  config u := if u = w then a else p.config u
  default_outside u hu := by
    rw [Finset.mem_insert, not_or] at hu
    simp [hu.1, p.default_outside u hu.2]

@[simp]
theorem insert_support (p : PatternPresentation ι) (w : FreeMonoid ι) (a : ℕ) :
    (p.insert w a).support = Insert.insert w p.support := by rfl

@[simp]
theorem insert_config_self (p : PatternPresentation ι) (w : FreeMonoid ι) (a : ℕ) :
    (p.insert w a).config w = a := by simp [insert]

theorem insert_config_of_ne (p : PatternPresentation ι) {w u : FreeMonoid ι} (a : ℕ)
    (hu : u ≠ w) : (p.insert w a).config u = p.config u := by simp [insert, hu]

/-- Build a `PatternPresentation` from an association list (first occurrence wins). -/
def ofList (l : List (FreeMonoid ι × ℕ)) : PatternPresentation ι where
  support := (l.map Prod.fst).toFinset
  config w := (l.lookup w).getD 0
  default_outside w hw := by
    have hnone : l.lookup w = none := List.lookup_eq_none_iff.mpr fun a ha ↦
      bne_iff_ne.mpr fun heq ↦ hw (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨a, ha, heq.symm⟩))
    simp [hnone]

@[simp]
theorem ofList_support (l : List (FreeMonoid ι × ℕ)) :
    (ofList l).support = (l.map Prod.fst).toFinset := by rfl

@[simp]
theorem ofList_config (l : List (FreeMonoid ι × ℕ)) (w : FreeMonoid ι) :
    (ofList l).config w = (l.lookup w).getD 0 := by rfl

theorem ofList_config_of_nodupKeys {l : List (FreeMonoid ι × ℕ)}
    (hl : (l.map Prod.fst).Nodup) {w : FreeMonoid ι} {a : ℕ} (hmem : (w, a) ∈ l) :
    (ofList l).config w = a := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [ofList, List.lookup]
    · have hne : w ≠ hd.1 := fun heq ↦ hl.1 ⟨(w, a), htl, heq⟩
      have hbeq : (w == hd.1) = false := beq_false_of_ne hne
      rw [ofList_config, List.lookup, hbeq]
      exact ih hl.2 htl

private def entriesFinset (p : PatternPresentation ι) : Finset (FreeMonoid ι × ℕ) :=
  p.support.image fun w ↦ (w, p.config w)

private lemma mem_entriesFinset_iff {p : PatternPresentation ι} {x : FreeMonoid ι × ℕ} :
    x ∈ entriesFinset p ↔ x.1 ∈ p.support ∧ x.2 = p.config x.1 := by
  simp only [entriesFinset, Finset.mem_image]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ ⟨hw, rfl⟩, fun ⟨hw, hx⟩ ↦ ⟨x.1, hw, Prod.ext rfl hx.symm⟩⟩

private lemma erase_default_aux {p : PatternPresentation ι}
    {w u : FreeMonoid ι} (hu : u ∉ p.support.erase w) :
    (if u = w then 0 else p.config u) = 0 := by
  by_cases huw : u = w
  · simp [huw]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huw)]
    exact p.default_outside u fun hm ↦ hu (Finset.mem_erase.mpr ⟨huw, hm⟩)

/-- Remove word `w` from the support of `p`, setting `config w = 0`. -/
def erase (p : PatternPresentation ι) (w : FreeMonoid ι) : PatternPresentation ι where
  support := p.support.erase w
  config u := if u = w then 0 else p.config u
  default_outside _ hu := erase_default_aux hu

@[simp]
theorem erase_support (p : PatternPresentation ι) (w : FreeMonoid ι) :
    (p.erase w).support = p.support.erase w := by rfl

@[simp]
theorem erase_config_of_ne (p : PatternPresentation ι) {w u : FreeMonoid ι} (h : u ≠ w) :
    (p.erase w).config u = p.config u := by simp [erase, h]

end Core

section PrimcodablePattern

variable {ι : Type} [Primcodable ι]

/-- Predicate on `ℕ` identifying binary finite-set codes of valid pattern presentations. -/
def ValidCode (n : ℕ) : Prop :=
  (∀ k ∈ n.bitIndices, k ∈ Set.range (Encodable.encode : (FreeMonoid ι × ℕ) → ℕ)) ∧
    ∀ x ∈ n.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι × ℕ)),
      ∀ y ∈ n.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι × ℕ)),
        x.1 = y.1 → x.2 = y.2

instance instDecidablePredValidCode : DecidablePred (ValidCode (ι := ι)) :=
  fun n ↦
    let _ := Encodable.decidableRangeEncode (FreeMonoid ι × ℕ)
    let _ := Encodable.decidableEqOfEncodable (FreeMonoid ι × ℕ)
    let _ : DecidableEq (FreeMonoid ι) := Encodable.decidableEqOfEncodable (FreeMonoid ι)
    inferInstanceAs (Decidable ((∀ k ∈ n.bitIndices,
      k ∈ Set.range (Encodable.encode : (FreeMonoid ι × ℕ) → ℕ)) ∧
      ∀ x ∈ n.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι × ℕ)),
        ∀ y ∈ n.bitIndices.filterMap (Encodable.decode₂ (FreeMonoid ι × ℕ)),
          x.1 = y.1 → x.2 = y.2))

theorem primrecPred_validCode : PrimrecPred (ValidCode (ι := ι)) := by
  refine primrecPred_validFinsetCode.and ?_
  have hinner : PrimrecRel (fun (y : FreeMonoid ι × ℕ)
      (p : List (FreeMonoid ι × ℕ) × (FreeMonoid ι × ℕ)) ↦ p.2.1 = y.1 → p.2.2 = y.2) := by
    have heq1 : PrimrecPred (fun q : (FreeMonoid ι × ℕ) ×
        (List (FreeMonoid ι × ℕ) × (FreeMonoid ι × ℕ)) ↦ q.2.2.1 = q.1.1) :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    have heq2 : PrimrecPred (fun q : (FreeMonoid ι × ℕ) ×
        (List (FreeMonoid ι × ℕ) × (FreeMonoid ι × ℕ)) ↦ q.2.2.2 = q.1.2) :=
      Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)
    exact (heq1.not.or heq2).of_eq fun _ ↦ imp_iff_not_or.symm
  have hrel : PrimrecRel (fun (x : FreeMonoid ι × ℕ) (l : List (FreeMonoid ι × ℕ)) ↦
      ∀ y ∈ l, x.1 = y.1 → x.2 = y.2) :=
    (PrimrecRel.forall_mem_list hinner).comp Primrec.snd (Primrec.pair Primrec.snd Primrec.fst)
  exact ((PrimrecRel.forall_mem_list hrel).comp primrec_listOfCode primrec_listOfCode).of_eq
    fun _ ↦ Iff.rfl

instance instPrimcodableValidCode : Primcodable {n : ℕ // ValidCode (ι := ι) n} :=
  Primcodable.subtype primrecPred_validCode

end PrimcodablePattern

section PrimcodablePatternOps

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

/-- Canonical equivalence between `PatternPresentation ι` and `{n : ℕ // ValidCode n}`. -/
def equivValidCode :
    PatternPresentation ι ≃ {n : ℕ // ValidCode (ι := ι) n} where
  toFun p := ⟨finsetToCode (entriesFinset p), fun k hk ↦ by
    have hk' : k ∈ (entriesFinset p).image Encodable.encode := by
      have hk1 : k ∈ Finset.equivBitIndices (finsetToCode (entriesFinset p)) := by
        rw [Finset.equivBitIndices_apply, List.mem_toFinset]
        exact hk
      rwa [finsetToCode, Finset.equivBitIndices.apply_symm_apply] at hk1
    rcases Finset.mem_image.mp hk' with ⟨x, _, rfl⟩
    exact Set.mem_range_self x, fun x hx y hy hxy ↦ by
      change x ∈ listOfCode (finsetToCode (entriesFinset p)) at hx
      change y ∈ listOfCode (finsetToCode (entriesFinset p)) at hy
      rw [mem_listOfCode_finsetToCode, mem_entriesFinset_iff] at hx hy
      rw [hx.2, hy.2, hxy]⟩
  invFun c := ofList (listOfCode c.1)
  left_inv p := by
    ext w
    · simp only [ofList_support, List.mem_toFinset, List.mem_map, Prod.exists]
      constructor
      · rintro ⟨_, a, hmem, rfl⟩
        rw [mem_listOfCode_finsetToCode, mem_entriesFinset_iff] at hmem
        exact hmem.1
      · intro hw
        exact ⟨w, p.config w, mem_listOfCode_finsetToCode.mpr
          (mem_entriesFinset_iff.mpr ⟨hw, rfl⟩), rfl⟩
    · simp only [ofList_config]
      by_cases hw : w ∈ p.support
      · have hmem : (w, p.config w) ∈ listOfCode (finsetToCode (entriesFinset p)) :=
          mem_listOfCode_finsetToCode.mpr (mem_entriesFinset_iff.mpr ⟨hw, rfl⟩)
        have hnodup : ((listOfCode (α := FreeMonoid ι × ℕ)
            (finsetToCode (entriesFinset p))).map Prod.fst).Nodup := by
          refine (List.nodup_map_iff_inj_on
            (nodup_listOfCode (α := FreeMonoid ι × ℕ) _)).mpr ?_
          intro x hx y hy hxy
          rw [mem_listOfCode_finsetToCode, mem_entriesFinset_iff] at hx hy
          exact Prod.ext hxy (hx.2.trans (hxy ▸ hy.2.symm))
        exact ofList_config_of_nodupKeys hnodup hmem
      · have hnone : (listOfCode (α := FreeMonoid ι × ℕ)
            (finsetToCode (entriesFinset p))).lookup w = none := by
          rw [List.lookup_eq_none_iff]
          intro a ha
          rw [bne_iff_ne]
          intro heq
          rw [mem_listOfCode_finsetToCode, mem_entriesFinset_iff] at ha
          exact hw (heq ▸ ha.1)
        rw [hnone, Option.getD_none, p.default_outside w hw]
  right_inv c := by
    apply Subtype.ext
    dsimp only
    have hnodup : ((listOfCode (α := FreeMonoid ι × ℕ) c.1).map Prod.fst).Nodup := by
      refine (List.nodup_map_iff_inj_on (nodup_listOfCode (α := FreeMonoid ι × ℕ) c.1)).mpr ?_
      intro x hx y hy hxy
      exact Prod.ext hxy (c.2.2 x hx y hy hxy)
    have hent : entriesFinset (ofList (listOfCode (α := FreeMonoid ι × ℕ) c.1)) =
        (listOfCode (α := FreeMonoid ι × ℕ) c.1).toFinset := by
      ext x
      rw [mem_entriesFinset_iff, ofList_support, List.mem_toFinset, List.mem_map,
        List.mem_toFinset]
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hx2⟩
        have hval := ofList_config_of_nodupKeys hnodup hy
        have hxy : x = y := Prod.ext hyx.symm (hx2.trans (hyx ▸ hval))
        exact hxy ▸ hy
      · intro hx
        exact ⟨⟨x, hx, rfl⟩, (ofList_config_of_nodupKeys hnodup hx).symm⟩
    change finsetToCode (entriesFinset (ofList (listOfCode (α := FreeMonoid ι × ℕ) c.1))) = c.1
    rw [hent]
    exact finsetToCode_listOfCode c.2.1

instance instPrimcodablePatternPresentation : Primcodable (PatternPresentation ι) :=
  Primcodable.ofEquiv {n : ℕ // ValidCode (ι := ι) n} equivValidCode

/-- Canonical association list `List (FreeMonoid ι × ℕ)` of entries of `p`. -/
def toList (p : PatternPresentation ι) : List (FreeMonoid ι × ℕ) :=
  listOfCode (equivValidCode p).1

theorem nodup_toList (p : PatternPresentation ι) : (toList p).Nodup :=
  nodup_listOfCode _

theorem mem_toList_iff {p : PatternPresentation ι} {x : FreeMonoid ι × ℕ} :
    x ∈ toList p ↔ x.1 ∈ p.support ∧ x.2 = p.config x.1 := by
  simp only [toList, equivValidCode, Equiv.coe_fn_mk, mem_listOfCode_finsetToCode,
    mem_entriesFinset_iff]

@[simp]
theorem ofList_toList (p : PatternPresentation ι) : ofList (toList p) = p :=
  equivValidCode.left_inv p

theorem primrec_toList : Primrec (toList (ι := ι)) := by
  have heqv : Primrec (equivValidCode (ι := ι)) := Primrec.of_equiv
  have hsub : Primrec (fun c : {n : ℕ // ValidCode (ι := ι) n} ↦ c.1) :=
    Primrec.subtype_val
  exact primrec_listOfCode.comp (hsub.comp heqv)

theorem primrec_ofList : Primrec (ofList (ι := ι)) := by
  rw [← Primrec.encode_iff]
  have henc_entry : Primrec₂ (fun (l : List (FreeMonoid ι × ℕ)) (x : FreeMonoid ι × ℕ) ↦
      Encodable.encode (x.1, (l.lookup x.1).getD 0)) := by
    have hlook : Primrec fun q : List (FreeMonoid ι × ℕ) × (FreeMonoid ι × ℕ) ↦
        (q.1.lookup q.2.1).getD 0 :=
      Primrec.option_getD.comp
        (Primrec.listLookup.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const 0)
    exact (Primrec.encode.comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) hlook)).to₂
  have hcode : Primrec fun l : List (FreeMonoid ι × ℕ) ↦
      Finset.equivBitIndices.symm
        ((l.map fun x ↦ Encodable.encode (x.1, (l.lookup x.1).getD 0)).toFinset) :=
    Primrec.equivBitIndices_symm_toFinset.comp (Primrec.list_map Primrec.id henc_entry)
  refine hcode.of_eq fun l ↦ ?_
  change Finset.equivBitIndices.symm _ = (equivValidCode (ofList l)).1
  dsimp only [equivValidCode, finsetToCode]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image,
    mem_entriesFinset_iff, ofList_support, ofList_config]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x.1, (l.lookup x.1).getD 0), ⟨⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨xy, ⟨hsupp, hcfg⟩, rfl⟩
    rcases hsupp with ⟨x, hx, hxw⟩
    have hpair : (xy.1, xy.2) = (x.1, (l.lookup x.1).getD 0) :=
      Prod.ext hxw.symm (hcfg.trans (by rw [hxw]))
    exact ⟨x, hx, congrArg Encodable.encode hpair.symm⟩

theorem insert_eq_ofList_cons (p : PatternPresentation ι) (w : FreeMonoid ι) (a : ℕ) :
    p.insert w a = ofList ((w, a) :: toList p) := by
  ext u
  · simp only [insert_support, ofList_support, List.map_cons, List.toFinset_cons,
      Finset.mem_insert, List.mem_toFinset, List.mem_map, Prod.exists, mem_toList_iff]
    refine or_congr_right ?_
    exact ⟨fun hu ↦ ⟨u, p.config u, ⟨hu, rfl⟩, rfl⟩, fun ⟨_, _, ⟨hu, _⟩, hu'⟩ ↦ hu' ▸ hu⟩
  · simp only [insert, ofList_config]
    by_cases hu : u = w
    · subst hu; simp [List.lookup]
    · have hbeq : (u == w) = false := beq_false_of_ne hu
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      change p.config u =
        (match u == w with | true => some a | false => List.lookup u (toList p)).getD 0
      rw [hbeq]
      have htol : (ofList (toList p)).config u = p.config u :=
        congrFun (congrArg PatternPresentation.config (ofList_toList p)) u
      rw [← ofList_config (toList p) u, htol]

theorem primrec_insert : Primrec (fun q : PatternPresentation ι × FreeMonoid ι × ℕ ↦
    q.1.insert q.2.1 q.2.2) := by
  have hcons : Primrec (fun q : PatternPresentation ι × FreeMonoid ι × ℕ ↦
      (q.2.1, q.2.2) :: toList q.1) :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)) (primrec_toList.comp Primrec.fst)
  exact (primrec_ofList.comp hcons).of_eq fun q ↦ (insert_eq_ofList_cons q.1 q.2.1 q.2.2).symm

/-- Enumerate all pattern presentations with support `W` and values in `A`. -/
def allPatterns (W : List (FreeMonoid ι)) (A : List ℕ) : List (PatternPresentation ι) :=
  W.foldr (fun w acc ↦ acc.flatMap fun p ↦ A.map fun a ↦ p.insert w a) [empty]

theorem primrec_allPatterns : Primrec₂ (allPatterns (ι := ι)) := by
  have hins : Primrec₂ (fun (s : ((List ℕ × List (FreeMonoid ι)) ×
      (FreeMonoid ι × List (PatternPresentation ι))) × PatternPresentation ι) (c : ℕ) ↦
      s.2.insert s.1.2.1 c) :=
    Primrec₂.mk (primrec_insert.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)))
  have hinner : Primrec₂ (fun (r : (List ℕ × List (FreeMonoid ι)) ×
      (FreeMonoid ι × List (PatternPresentation ι))) (p : PatternPresentation ι) ↦
      r.1.1.map fun c ↦ p.insert r.2.1 c) :=
    (Primrec.list_map (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hins).to₂
  have hstep : Primrec₂ (fun (q : List ℕ × List (FreeMonoid ι))
      (bs : FreeMonoid ι × List (PatternPresentation ι)) ↦
      bs.2.flatMap fun p ↦ q.1.map fun c ↦ p.insert bs.1 c) :=
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hinner).to₂
  have hfold : Primrec (fun q : List ℕ × List (FreeMonoid ι) ↦
      q.2.foldr (fun w acc ↦ acc.flatMap fun p ↦ q.1.map fun c ↦ p.insert w c) [empty]) :=
    Primrec.list_foldr Primrec.snd (Primrec.const [empty]) hstep
  exact (hfold.comp (Primrec.pair Primrec.snd Primrec.fst)).to₂.of_eq fun _ _ ↦ rfl

omit [Primcodable ι] in
theorem mem_allPatterns_iff_of_nodup {W : List (FreeMonoid ι)} (hW : W.Nodup)
    {A : List ℕ} {p : PatternPresentation ι} :
    p ∈ allPatterns W A ↔ p.support = W.toFinset ∧ ∀ w ∈ W, p.config w ∈ A := by
  induction W generalizing p with
  | nil =>
    simp only [allPatterns, List.foldr_nil, List.mem_singleton, List.toFinset_nil,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ by ext w <;> simp [h, p.default_outside]⟩
  | cons w ws ih =>
    rw [List.nodup_cons] at hW
    simp only [allPatterns, List.foldr_cons, List.mem_flatMap, List.mem_map] at *
    constructor
    · rintro ⟨p₀, hp₀, a, ha, rfl⟩
      obtain ⟨hsupp, hcfg⟩ := (ih hW.2).mp hp₀
      refine ⟨by simp [hsupp], fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hus
      · simpa using ha
      · have hne : u ≠ w := fun h ↦ hW.1 (h ▸ hus)
        simpa [insert_config_of_ne _ _ hne] using hcfg u hus
    · rintro ⟨hsupp, hcfg⟩
      let p₀ := p.erase w
      have hsupp₀ : p₀.support = ws.toFinset := by
        rw [erase_support, hsupp, List.toFinset_cons]
        exact Finset.erase_insert (mt List.mem_toFinset.mp hW.1)
      have hp₀ : p₀ ∈ ws.foldr (fun u acc ↦ acc.flatMap fun q ↦ A.map fun b ↦ q.insert u b)
          [empty] := (ih hW.2).mpr ⟨hsupp₀, fun u hu ↦ by
        have hne : u ≠ w := fun h ↦ hW.1 (h ▸ hu)
        rw [erase_config_of_ne p hne]
        exact hcfg u (List.mem_cons_of_mem w hu)⟩
      refine ⟨p₀, hp₀, p.config w, hcfg w List.mem_cons_self, ?_⟩
      ext u
      · rw [insert_support, hsupp₀, hsupp, List.toFinset_cons]
      · by_cases hu : u = w
        · subst hu; simp
        · rw [insert_config_of_ne p₀ _ hu, erase_config_of_ne p hu]

end PrimcodablePatternOps

end PatternPresentation

/-! ### 5. SFT presentations `(A, ℱ)` and their `Primcodable` / `Primrec` API -/

/-- An SFT presentation `(A, ℱ)` consisting of a finite alphabet `A ⊂ ℕ` and a finite set `ℱ` of
forbidden pattern presentations with symbols in `A`. -/
@[ext]
structure SFTPresentation (ι : Type) [DecidableEq ι] where
  /-- Finite alphabet `A ⊂ ℕ`. -/
  alphabet : Finset ℕ
  /-- Finite set `ℱ` of forbidden pattern presentations. -/
  forbidden : Finset (PatternPresentation ι)
  /-- Every forbidden pattern assigns only symbols in `alphabet`. -/
  pattern_mem_alphabet : ∀ p ∈ forbidden, ∀ w ∈ p.support, p.config w ∈ alphabet

namespace SFTPresentation

section Core

variable {ι : Type} [DecidableEq ι]

/-- Canonical duplicate-free list of alphabet symbols of an SFT presentation `P`. -/
def alphabetList (P : SFTPresentation ι) : List ℕ :=
  (Finset.equivBitIndices.symm P.alphabet).bitIndices

theorem mem_alphabetList_iff {P : SFTPresentation ι} {a : ℕ} :
    a ∈ P.alphabetList ↔ a ∈ P.alphabet := by
  rw [alphabetList, ← List.mem_toFinset, ← Finset.equivBitIndices_apply,
    Finset.equivBitIndices.apply_symm_apply]

theorem nodup_alphabetList (P : SFTPresentation ι) : P.alphabetList.Nodup :=
  Nat.bitIndices_nodup

end Core

section PrimcodableSFT

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

/-- Predicate on `ℕ × ℕ` identifying binary finite-set code pairs of valid SFT presentations. -/
def ValidCode (c : ℕ × ℕ) : Prop :=
  (∀ k ∈ c.2.bitIndices, k ∈ Set.range (Encodable.encode : PatternPresentation ι → ℕ)) ∧
    ∀ p ∈ c.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι)),
      ∀ xy ∈ PatternPresentation.toList p, xy.2 ∈ Finset.equivBitIndices c.1

instance instDecidablePredValidCode : DecidablePred (ValidCode (ι := ι)) := fun c ↦
  let _ := Encodable.decidableRangeEncode (PatternPresentation ι)
  inferInstanceAs (Decidable ((∀ k ∈ c.2.bitIndices,
    k ∈ Set.range (Encodable.encode : PatternPresentation ι → ℕ)) ∧
    ∀ p ∈ c.2.bitIndices.filterMap (Encodable.decode₂ (PatternPresentation ι)),
      ∀ xy ∈ PatternPresentation.toList p, xy.2 ∈ Finset.equivBitIndices c.1))

theorem primrecPred_validCode : PrimrecPred (ValidCode (ι := ι)) := by
  refine (primrecPred_validFinsetCode.comp Primrec.snd).and ?_
  have hmemA : PrimrecRel (fun (xy : FreeMonoid ι × ℕ) (c1 : ℕ) ↦
      xy.2 ∈ Finset.equivBitIndices c1) :=
    Primrec.mem_equivBitIndices.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hinner0 : PrimrecRel (fun (l : List (FreeMonoid ι × ℕ)) (c1 : ℕ) ↦
      ∀ xy ∈ l, xy.2 ∈ Finset.equivBitIndices c1) :=
    PrimrecRel.forall_mem_list hmemA
  have hinner : PrimrecRel (fun (p : PatternPresentation ι) (c1 : ℕ) ↦
      ∀ xy ∈ p.toList, xy.2 ∈ Finset.equivBitIndices c1) :=
    hinner0.comp (PatternPresentation.primrec_toList.comp Primrec.fst) Primrec.snd
  exact ((PrimrecRel.forall_mem_list hinner).comp
    (primrec_listOfCode.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦ Iff.rfl

/-- Canonical equivalence between `SFTPresentation ι` and `{c : ℕ × ℕ // ValidCode c}`. -/
def equivValidCode :
    SFTPresentation ι ≃ {c : ℕ × ℕ // ValidCode (ι := ι) c} where
  toFun P := ⟨(Finset.equivBitIndices.symm P.alphabet, finsetToCode P.forbidden),
    fun k hk ↦ by
      have hk' : k ∈ P.forbidden.image Encodable.encode := by
        have hk1 : k ∈ Finset.equivBitIndices (finsetToCode P.forbidden) := by
          rw [Finset.equivBitIndices_apply, List.mem_toFinset]
          exact hk
        rwa [finsetToCode, Finset.equivBitIndices.apply_symm_apply] at hk1
      rcases Finset.mem_image.mp hk' with ⟨p, _, rfl⟩
      exact Set.mem_range_self p,
    fun p hp xy hxy ↦ by
      change p ∈ listOfCode (finsetToCode P.forbidden) at hp
      rw [mem_listOfCode_finsetToCode] at hp
      rw [PatternPresentation.mem_toList_iff] at hxy
      simpa [hxy.2] using P.pattern_mem_alphabet p hp xy.1 hxy.1⟩
  invFun c :=
    { alphabet := Finset.equivBitIndices c.1.1
      forbidden := (listOfCode c.1.2).toFinset
      pattern_mem_alphabet := fun p hp w hw ↦ by
        rw [List.mem_toFinset] at hp
        exact c.2.2 p hp (w, p.config w) (PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩) }
  left_inv P := by
    ext a
    · simp
    · simp [listOfCode_finsetToCode_toFinset]
  right_inv c := by
    ext
    · simp
    · change finsetToCode (listOfCode c.1.2).toFinset = c.1.2
      exact finsetToCode_listOfCode c.2.1

instance instPrimcodableValidCode : Primcodable {c : ℕ × ℕ // ValidCode (ι := ι) c} :=
  Primcodable.subtype primrecPred_validCode

instance instPrimcodableSFTPresentation : Primcodable (SFTPresentation ι) :=
  Primcodable.ofEquiv {c : ℕ × ℕ // ValidCode (ι := ι) c} equivValidCode

/-- Canonical duplicate-free list of forbidden patterns of an SFT presentation `P`. -/
def forbiddenList (P : SFTPresentation ι) : List (PatternPresentation ι) :=
  listOfCode (equivValidCode P).1.2

theorem mem_forbiddenList_iff {P : SFTPresentation ι} {p : PatternPresentation ι} :
    p ∈ P.forbiddenList ↔ p ∈ P.forbidden := by
  simp only [forbiddenList, equivValidCode, Equiv.coe_fn_mk, mem_listOfCode_finsetToCode]

theorem nodup_forbiddenList (P : SFTPresentation ι) : P.forbiddenList.Nodup :=
  nodup_listOfCode _

theorem primrec_alphabetList : Primrec (alphabetList (ι := ι)) :=
  Primrec.nat_bitIndices.comp (Primrec.fst.comp
    (Primrec.subtype_val.comp (Primrec.of_equiv (e := equivValidCode (ι := ι)))))

theorem primrec_forbiddenList : Primrec (forbiddenList (ι := ι)) :=
  primrec_listOfCode.comp (Primrec.snd.comp
    (Primrec.subtype_val.comp (Primrec.of_equiv (e := equivValidCode (ι := ι)))))

/-- Construct an SFT presentation from lists `(A, F)`, keeping patterns of `F` with symbols
in `A`. -/
def ofLists (A : List ℕ) (F : List (PatternPresentation ι)) : SFTPresentation ι where
  alphabet := A.toFinset
  forbidden := (F.filter fun p ↦ p.toList.all fun xy ↦ decide (xy.2 ∈ A)).toFinset
  pattern_mem_alphabet := fun p hp w hw ↦ by
    simp only [List.mem_toFinset, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hp
    exact List.mem_toFinset.mpr (hp.2 (w, p.config w)
      (PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩))

@[simp]
theorem ofLists_alphabet (A : List ℕ) (F : List (PatternPresentation ι)) :
    (ofLists A F).alphabet = A.toFinset := by rfl

@[simp]
theorem mem_ofLists_forbidden_iff {A : List ℕ} {F : List (PatternPresentation ι)}
    {p : PatternPresentation ι} :
    p ∈ (ofLists A F).forbidden ↔ p ∈ F ∧ ∀ xy ∈ p.toList, xy.2 ∈ A := by
  simp only [ofLists, List.mem_toFinset, List.mem_filter, List.all_eq_true, decide_eq_true_eq]

theorem primrec_ofLists : Primrec₂ (ofLists (ι := ι)) := by
  rw [← Primrec₂.encode_iff]
  have hmemA : PrimrecRel (fun (xy : FreeMonoid ι × ℕ) (A : List ℕ) ↦ xy.2 ∈ A) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.snd (Primrec.snd.comp Primrec.fst)).of_eq
      fun q ↦ by simp
  have hp_ok : PrimrecRel (fun (p : PatternPresentation ι) (A : List ℕ) ↦
      ∀ xy ∈ p.toList, xy.2 ∈ A) :=
    (PrimrecRel.forall_mem_list hmemA).comp
      (PatternPresentation.primrec_toList.comp Primrec.fst) Primrec.snd
  have hfilt : Primrec₂ (fun (A : List ℕ) (F : List (PatternPresentation ι)) ↦
      F.filter fun p ↦ decide (∀ xy ∈ p.toList, xy.2 ∈ A)) :=
    (PrimrecRel.listFilter hp_ok).swap
  have hcode1 : Primrec₂ (fun (A : List ℕ) (_ : List (PatternPresentation ι)) ↦
      Finset.equivBitIndices.symm A.toFinset) :=
    (Primrec.equivBitIndices_symm_toFinset.comp Primrec.fst).to₂
  have hcode2 : Primrec₂ (fun (A : List ℕ) (F : List (PatternPresentation ι)) ↦
      Finset.equivBitIndices.symm
        (((F.filter fun p ↦ decide (∀ xy ∈ p.toList, xy.2 ∈ A)).map Encodable.encode).toFinset)) :=
    (Primrec.equivBitIndices_symm_toFinset.comp
      (Primrec.list_map hfilt (Primrec.encode.comp Primrec.snd).to₂)).to₂
  refine (Primrec.encode.comp (Primrec.pair hcode1 hcode2)).to₂.of_eq fun A F ↦ ?_
  have hp : (Finset.equivBitIndices.symm A.toFinset,
      Finset.equivBitIndices.symm
        (((F.filter fun p ↦ decide (∀ xy ∈ p.toList, xy.2 ∈ A)).map Encodable.encode).toFinset)) =
      (equivValidCode (ofLists A F)).1 := by
    refine Prod.ext rfl ?_
    dsimp only [equivValidCode, finsetToCode, ofLists]
    congr 1
    ext k
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.all_eq_true, decide_eq_true_eq]
  exact congrArg Encodable.encode hp

end PrimcodableSFT

end SFTPresentation

end Papers.arxiv_2401_10347

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v6), https://arxiv.org/abs/2401.06662v6,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.InversionVincular
public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import PaperLib.Combinatorics.Words.PatternOccurrence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Sublists
public import Mathlib.Logic.Relation
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic

/-!
# Inversion Sequences, Canonical Carrier Bridge, and Pattern Avoidance

Base definitions and structural lemmas for inversion sequences, the Lehmer-variant bijection with
permutations, the equivalence with the canonical carrier `Combinatorics.InversionSequence`, and
pattern containment and avoidance on words, permutations, and inversion sequences.

## Main declarations

- **Inversion sequences and Lehmer-variant bijection**: `IsInversionSeq`, `allInversionSeqs`,
  `inversionSeqs`, `card_inversionSeqs`, `permInversionEntry`, `permToInversionSeq`,
  `permToInversionSeq_injective`, `permEquivInversionSeq`, `example1Perm`,
  `permToInversionSeq_example1Perm`.
- **Canonical carrier bridge**: `inversionSeqToList`, `inversionSeqsEquiv`,
  `permEquivCanonicalInversionSeq`, `permEquivCanonicalInversionSeq_eq_permEquiv`,
  `permEquivCanonicalInversionSeq_example1Perm`, bridging `{e : List ℕ // e ∈ inversionSeqs n}`
  with `Combinatorics.InversionSequence n` and `Combinatorics.InversionSequence.permEquiv`.
- **Pattern containment and avoidance**: `WordContains`, `WordAvoids`, sublist/monotone-map
  invariance, explicit index characterizations (`wordContains_10_iff`, `wordContains_102_iff`,
  `wordContains_120_iff`, `wordContains_201_iff`, `wordContains_210_iff`, `wordContains_110_iff`,
  `wordContains_100_iff`, `wordContains_1010_iff`, `wordContains_decreasing_iff`), bridges to
  `Equiv.Perm.ContainsPattern`, `List.AvoidsWordPattern` (`wordAvoids_iff_avoidsWordPattern`,
  `forall_wordAvoids_iff_avoidsWordPatternSet`), `IsPermClass`, `permAv`, `IsPermBasis`,
  `invSeqClass`, `invSeqsAvoiding`, `canonicalInvSeqsAvoiding`,
  `invSeqsAvoidingEquivCanonical`, `card_canonicalInvSeqsAvoiding`,
  `invSeqsAvoiding_eq_filter_avoidsWordPatternSet`,
  `canonicalInvSeqsAvoiding_eq_filter_avoidsWordPatternSet`, and concrete Example 1.3 witnesses
  (`example3Perm`, `example3Perm_contains_312`, `example3Perm_avoids_321`).

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6):
- Section 1, lines 150–188: `IsInversionSeq`, `allInversionSeqs`, `inversionSeqs`,
  `permEquivInversionSeq`, `permToInversionSeq_example1Perm`, `inversionSeqToList`,
  `inversionSeqsEquiv`, `permEquivCanonicalInversionSeq`,
  `permEquivCanonicalInversionSeq_example1Perm`, `WordContains`, `WordAvoids`, `IsPermClass`,
  `permAv`, `IsPermBasis`, `invSeqClass`, `invSeqsAvoiding`, `canonicalInvSeqsAvoiding`,
  `invSeqsAvoidingEquivCanonical`, `example3_perm_contains_312`, `example3_perm_avoids_321`,
  `example3Perm`, `example3Perm_contains_312`, `example3Perm_avoids_321`,
  `example3_isInversionSeq`, `example3_invSeq_contains_1002`, `example3_invSeq_avoids_201`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Inversion sequences and the Lehmer-variant bijection -/

/-- A word `e : List ℕ` is an inversion sequence when `e[i] ≤ i` for every `i : Fin e.length`. -/
def IsInversionSeq (e : List ℕ) : Prop := ∀ i : Fin e.length, e[i] ≤ i.1
theorem isInversionSeq_def (e : List ℕ) :
    IsInversionSeq e ↔ ∀ i : Fin e.length, e[i] ≤ i.1 := Iff.rfl
/-- Index-bound characterization of `IsInversionSeq` over `ℕ`. -/
theorem isInversionSeq_iff_getElem (e : List ℕ) :
    IsInversionSeq e ↔ ∀ (i : ℕ) (hi : i < e.length), e[i] ≤ i :=
  ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h ⟨i, hi⟩ ↦ h i hi⟩
instance instDecidablePredIsInversionSeq : DecidablePred IsInversionSeq :=
  fun e ↦ inferInstanceAs (Decidable (∀ i : Fin e.length, e[i] ≤ i.1))
@[simp] theorem isInversionSeq_nil : IsInversionSeq [] := fun i ↦ Fin.elim0 i

@[simp, grind =] theorem isInversionSeq_singleton_iff {a : ℕ} :
    IsInversionSeq [a] ↔ a = 0 := by
  rw [isInversionSeq_iff_getElem]; refine ⟨fun h ↦ by simpa using h 0 (by simp), ?_⟩
  rintro rfl i hi; simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; simp

theorem IsInversionSeq.head_eq_zero {a : ℕ} {t : List ℕ} (h : IsInversionSeq (a :: t)) :
    a = 0 := by simpa using h ⟨0, by simp⟩

@[simp] theorem isInversionSeq_append_singleton_iff {e : List ℕ} {k : ℕ} :
    IsInversionSeq (e ++ [k]) ↔ IsInversionSeq e ∧ k ≤ e.length := by
  rw [isInversionSeq_iff_getElem, isInversionSeq_iff_getElem]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, by simpa using h e.length (by simp)⟩, fun ⟨he, hk⟩ i hi ↦ ?_⟩
  · have hi' : i < (e ++ [k]).length := by simp; omega
    simpa [List.getElem_append_left hi] using h i hi'
  · simp only [List.length_append, List.length_singleton] at hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · simpa [List.getElem_append_left hlt] using he i hlt
    · simpa using hk

theorem IsInversionSeq.take {e : List ℕ} (he : IsInversionSeq e) (m : ℕ) :
    IsInversionSeq (e.take m) := by
  rw [isInversionSeq_iff_getElem] at he ⊢; intro i hi
  simpa [List.getElem_take] using he i (lt_of_lt_of_le hi (List.length_take_le' m e))
theorem IsInversionSeq.of_prefix {e₁ e₂ : List ℕ} (hp : e₁ <+: e₂) (he : IsInversionSeq e₂) :
    IsInversionSeq e₁ := by rcases hp with ⟨s, rfl⟩; simpa [List.take_left] using he.take e₁.length
@[simp] theorem isInversionSeq_replicate_zero (n : ℕ) : IsInversionSeq (List.replicate n 0) := by
  rw [isInversionSeq_iff_getElem]; intro _ _; simp

/-- The set `𝐈` of all finite inversion sequences. -/
def allInversionSeqs : Set (List ℕ) := {e | IsInversionSeq e}
theorem allInversionSeqs_def : allInversionSeqs = {e | IsInversionSeq e} := rfl
@[simp, grind =] theorem mem_allInversionSeqs {e : List ℕ} :
    e ∈ allInversionSeqs ↔ IsInversionSeq e := Iff.rfl

/-- The finset `𝐈_n` of all inversion sequences of length `n`, constructed recursively. -/
def inversionSeqs : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (inversionSeqs n).biUnion fun e ↦ (Finset.range (n + 1)).image fun k ↦ e ++ [k]
@[simp, grind =] theorem inversionSeqs_zero : inversionSeqs 0 = {[]} := rfl
theorem inversionSeqs_succ (n : ℕ) : inversionSeqs (n + 1) =
    (inversionSeqs n).biUnion fun e ↦ (Finset.range (n + 1)).image fun k ↦ e ++ [k] := rfl

@[simp, grind =] theorem mem_inversionSeqs {n : ℕ} {e : List ℕ} :
    e ∈ inversionSeqs n ↔ e.length = n ∧ IsInversionSeq e := by
  induction n generalizing e with
  | zero =>
    simp only [inversionSeqs_zero, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ isInversionSeq_nil⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ n ih =>
    rw [inversionSeqs_succ]; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, ih]
    refine ⟨fun ⟨e₀, ⟨hl, he₀⟩, k, hk, hcat⟩ ↦ hcat ▸
      ⟨by simp [hl], isInversionSeq_append_singleton_iff.mpr ⟨he₀, by omega⟩⟩, fun ⟨hl, he⟩ ↦ ?_⟩
    rcases e.eq_nil_or_concat with rfl | ⟨e₀, k, hcat⟩
    · simp at hl
    · rw [List.concat_eq_append] at hcat; subst hcat
      have hl₀ : e₀.length = n := by simpa using hl
      obtain ⟨he₀, hk⟩ := isInversionSeq_append_singleton_iff.mp he
      exact ⟨e₀, ⟨hl₀, he₀⟩, k, by omega, rfl⟩

@[simp, grind =] theorem card_inversionSeqs (n : ℕ) : (inversionSeqs n).card = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [inversionSeqs_succ, Finset.card_biUnion]
    · have hc : ∀ e ∈ inversionSeqs n,
          ((Finset.range (n + 1)).image fun k ↦ e ++ [k]).card = n + 1 := fun e _ ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_range]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, ih, smul_eq_mul, Nat.factorial_succ,
        Nat.mul_comm]
    · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu₁ hu₂; simp only [Finset.mem_image, Finset.mem_range] at hu₁ hu₂
      rcases hu₁ with ⟨_, _, rfl⟩; rcases hu₂ with ⟨_, _, heq⟩
      exact hne (by simpa using (congrArg List.dropLast heq).symm)

/-- The `j`-th Lehmer-variant entry of `π : Equiv.Perm (Fin n)`: the number of indices `i < j`
with `π j < π i` (inversions in which `π j` is the second, smaller entry). -/
def permInversionEntry {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i < j ∧ π j < π i).card
theorem permInversionEntry_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    permInversionEntry π j = (Finset.univ.filter fun i : Fin n ↦ i < j ∧ π j < π i).card := rfl

theorem permInversionEntry_le {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    permInversionEntry π j ≤ j.1 := by
  have hsub : ((Finset.univ.filter fun i : Fin n ↦ i < j ∧ π j < π i).image Fin.val) ⊆
      Finset.range j.1 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1
  calc permInversionEntry π j
      = ((Finset.univ.filter fun i : Fin n ↦ i < j ∧ π j < π i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range j.1).card := Finset.card_le_card hsub
    _ = j.1 := Finset.card_range j.1

@[simp, grind =] theorem permInversionEntry_one {n : ℕ} (j : Fin n) :
    permInversionEntry (1 : Equiv.Perm (Fin n)) j = 0 := by
  rw [permInversionEntry_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨hij, hji⟩ ↦ (lt_trans hij hji).false

/-- The inversion sequence associated to `π : Equiv.Perm (Fin n)` via `permInversionEntry`. -/
def permToInversionSeq {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (permInversionEntry π)
theorem permToInversionSeq_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permToInversionSeq π = List.ofFn (permInversionEntry π) := rfl
@[simp, grind =] theorem length_permToInversionSeq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToInversionSeq π).length = n := by simp [permToInversionSeq]
@[simp, grind =] theorem getElem_permToInversionSeq {n : ℕ} (π : Equiv.Perm (Fin n))
    (j : ℕ) (hj : j < (permToInversionSeq π).length) :
    (permToInversionSeq π)[j] = permInversionEntry π ⟨j, by simpa using hj⟩ := by
  simp [permToInversionSeq]
theorem isInversionSeq_permToInversionSeq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsInversionSeq (permToInversionSeq π) := by
  rw [isInversionSeq_iff_getElem]; intro j hj; rw [getElem_permToInversionSeq]
  exact permInversionEntry_le π ⟨j, by simpa using hj⟩
theorem permToInversionSeq_mem_inversionSeqs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permToInversionSeq π ∈ inversionSeqs n :=
  mem_inversionSeqs.mpr ⟨length_permToInversionSeq π, isInversionSeq_permToInversionSeq π⟩
@[simp, grind =] theorem permToInversionSeq_one (n : ℕ) :
    permToInversionSeq (1 : Equiv.Perm (Fin n)) = List.replicate n 0 :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [getElem_permToInversionSeq, List.getElem_replicate, permInversionEntry_one]

/-- The Lehmer-variant map `permToInversionSeq` on `Equiv.Perm (Fin n)` is injective. -/
theorem permToInversionSeq_injective {n : ℕ} : Function.Injective (@permToInversionSeq n) := by
  have hsdiff : ∀ (π : Equiv.Perm (Fin n)) (j : Fin n),
      (Finset.univ.filter (· ≤ j)).image π =
        Finset.univ \ (Finset.univ.filter (j < ·)).image π := fun π j ↦ by
    ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, not_exists, not_and]
    exact ⟨fun ⟨i, hij, h⟩ k hjk hπ ↦ not_lt_of_ge hij (π.injective (h.trans hπ.symm) ▸ hjk),
      fun h ↦ ⟨π.symm v, not_lt.mp fun hlt ↦ h _ hlt (π.apply_symm_apply v),
        π.apply_symm_apply v⟩⟩
  have hcf : ∀ (π : Equiv.Perm (Fin n)) (j : Fin n),
      (((Finset.univ.filter (· ≤ j)).image π).filter (π j < ·)).card =
        permInversionEntry π j := fun π j ↦ by
    rw [Finset.filter_image, Finset.card_image_of_injective _ π.injective, permInversionEntry_def]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hij, hlt⟩ ↦ ⟨lt_of_le_of_ne hij fun h ↦ (h ▸ hlt).false, hlt⟩,
      fun ⟨hij, hlt⟩ ↦ ⟨hij.le, hlt⟩⟩
  intro π σ hseq
  have hentry : ∀ j : Fin n, permInversionEntry π j = permInversionEntry σ j := fun j ↦ by
    simpa [permToInversionSeq, j.isLt] using congrArg (fun l : List ℕ ↦ l[j.1]?) hseq
  have hstep : ∀ j : Fin n, (∀ k : Fin n, j < k → π k = σ k) → π j = σ j := fun j htail ↦ by
    have hgt : (Finset.univ.filter (j < ·)).image π = (Finset.univ.filter (j < ·)).image σ := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hjk, hk⟩ ↦ ⟨k, hjk, (htail k hjk).symm.trans hk⟩,
        fun ⟨k, hjk, hk⟩ ↦ ⟨k, hjk, (htail k hjk).trans hk⟩⟩
    have himg : (Finset.univ.filter (· ≤ j)).image π = (Finset.univ.filter (· ≤ j)).image σ := by
      rw [hsdiff, hsdiff, hgt]
    let S := (Finset.univ.filter (· ≤ j)).image π
    have hπS : π j ∈ S := Finset.mem_image.mpr ⟨j, by simp, rfl⟩
    have hσS : σ j ∈ S := by
      change σ j ∈ (Finset.univ.filter (· ≤ j)).image π
      rw [himg]; exact Finset.mem_image.mpr ⟨j, by simp, rfl⟩
    have hcard : (S.filter (π j < ·)).card = (S.filter (σ j < ·)).card := by
      change (((Finset.univ.filter (· ≤ j)).image π).filter (π j < ·)).card =
        (((Finset.univ.filter (· ≤ j)).image π).filter (σ j < ·)).card
      rw [hcf, hentry j, himg, hcf]
    have hno_lt : ∀ {a b : Fin n}, a ∈ S → b ∈ S →
        (S.filter (a < ·)).card = (S.filter (b < ·)).card → ¬ a < b := fun _ hb hc hab ↦
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun v hv ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hv).1, hab.trans (Finset.mem_filter.mp hv).2⟩,
         fun heq ↦ (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨hb, hab⟩)).2.false⟩)).ne
        hc.symm
    exact le_antisymm (not_lt.mp (hno_lt hσS hπS hcard.symm)) (not_lt.mp (hno_lt hπS hσS hcard))
  have hind : ∀ m : ℕ, ∀ j : Fin n, n ≤ j.1 + m → π j = σ j := by
    intro m; induction m with
    | zero => intro j hj; omega
    | succ m ih => intro j hj; exact hstep j fun k hjk ↦ ih k (by have : j.1 < k.1 := hjk; omega)
  ext j; exact congrArg Fin.val (hind n j (by omega))

/-- The Lehmer-variant bijection between `Equiv.Perm (Fin n)` and `{e // e ∈ inversionSeqs n}`. -/
noncomputable def permEquivInversionSeq (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {e : List ℕ // e ∈ inversionSeqs n} :=
  Equiv.ofBijective
    (fun π ↦ ⟨permToInversionSeq π, permToInversionSeq_mem_inversionSeqs π⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ permToInversionSeq_injective (congrArg Subtype.val h), by
        rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe, card_inversionSeqs]⟩)

@[simp, grind =] theorem coe_permEquivInversionSeq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((permEquivInversionSeq n π : {e : List ℕ // e ∈ inversionSeqs n}) : List ℕ) =
      permToInversionSeq π := rfl
@[simp, grind =] theorem permToInversionSeq_symm_permEquivInversionSeq {n : ℕ}
    (e : {e : List ℕ // e ∈ inversionSeqs n}) :
    permToInversionSeq ((permEquivInversionSeq n).symm e) = e.1 :=
  congrArg Subtype.val ((permEquivInversionSeq n).apply_symm_apply e)

/-- The concrete length-8 permutation `51743862` (0-indexed as `![4, 0, 6, 3, 2, 7, 5, 1]`). -/
def example1Perm : Equiv.Perm (Fin 8) where
  toFun := ![4, 0, 6, 3, 2, 7, 5, 1]
  invFun := ![1, 7, 4, 3, 0, 6, 2, 5]
  left_inv := by decide
  right_inv := by decide
@[simp, grind =] theorem example1Perm_apply (i : Fin 8) :
    example1Perm i = (![4, 0, 6, 3, 2, 7, 5, 1] : Fin 8 → Fin 8) i := rfl
/-- The permutation `51743862` maps to the inversion sequence `01023026`. -/
theorem permToInversionSeq_example1Perm :
    permToInversionSeq example1Perm = [0, 1, 0, 2, 3, 0, 2, 6] := by decide

/-! ### 2. Canonical carrier bridge with `Combinatorics.InversionSequence` -/

/-- Convert a dependent inversion sequence `ρ : Combinatorics.InversionSequence n` to `List ℕ`. -/
def inversionSeqToList {n : ℕ} (ρ : Combinatorics.InversionSequence n) : List ℕ :=
  List.ofFn fun i ↦ (ρ i : ℕ)

theorem inversionSeqToList_def {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    inversionSeqToList ρ = List.ofFn fun i ↦ (ρ i : ℕ) := rfl

@[simp, grind =] theorem length_inversionSeqToList {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) : (inversionSeqToList ρ).length = n := by
  simp [inversionSeqToList]

@[simp, grind =] theorem getElem_inversionSeqToList {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) (i : ℕ)
    (hi : i < (inversionSeqToList ρ).length) :
    (inversionSeqToList ρ)[i] = (ρ ⟨i, by simpa using hi⟩ : ℕ) := by
  simp [inversionSeqToList]

theorem isInversionSeq_inversionSeqToList {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    IsInversionSeq (inversionSeqToList ρ) := by
  rw [isInversionSeq_iff_getElem]; intro i hi; rw [getElem_inversionSeqToList]
  exact ρ.val_le_coe ⟨i, by simpa using hi⟩

theorem inversionSeqToList_mem_inversionSeqs {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    inversionSeqToList ρ ∈ inversionSeqs n :=
  mem_inversionSeqs.mpr ⟨length_inversionSeqToList ρ, isInversionSeq_inversionSeqToList ρ⟩

@[simp, grind =] theorem inversionSeqToList_bot (n : ℕ) :
    inversionSeqToList (⊥ : Combinatorics.InversionSequence n) = List.replicate n 0 :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [getElem_inversionSeqToList, List.getElem_replicate,
      Combinatorics.InversionSequence.bot_apply]

theorem inversionSeqToList_injective {n : ℕ} :
    Function.Injective (@inversionSeqToList n) := by
  intro ρ₁ ρ₂ h; ext i
  simpa [inversionSeqToList, i.isLt] using congrArg (fun l : List ℕ ↦ l[i.1]?) h

/-- Equivalence between `{e : List ℕ // e ∈ inversionSeqs n}` and the canonical dependent lattice
`Combinatorics.InversionSequence n`. -/
def inversionSeqsEquiv (n : ℕ) :
    {e : List ℕ // e ∈ inversionSeqs n} ≃ Combinatorics.InversionSequence n where
  toFun e := Combinatorics.InversionSequence.ofBound
    (fun i ↦ e.1[i.1]'(by have := (mem_inversionSeqs.mp e.2).1; omega))
    (fun i ↦ (isInversionSeq_iff_getElem e.1).mp (mem_inversionSeqs.mp e.2).2 i.1
      (by have := (mem_inversionSeqs.mp e.2).1; omega))
  invFun ρ := ⟨inversionSeqToList ρ, inversionSeqToList_mem_inversionSeqs ρ⟩
  left_inv e := by
    ext1; apply List.ext_getElem
    · simp [(mem_inversionSeqs.mp e.2).1]
    · intro i hi₁ hi₂; simp [inversionSeqToList]
  right_inv ρ := by ext i; simp [inversionSeqToList]

theorem inversionSeqsEquiv_def (n : ℕ) :
    inversionSeqsEquiv n =
      { toFun := fun e ↦ Combinatorics.InversionSequence.ofBound
          (fun i ↦ e.1[i.1]'(by have := (mem_inversionSeqs.mp e.2).1; omega))
          (fun i ↦ (isInversionSeq_iff_getElem e.1).mp (mem_inversionSeqs.mp e.2).2 i.1
            (by have := (mem_inversionSeqs.mp e.2).1; omega)),
        invFun := fun ρ ↦ ⟨inversionSeqToList ρ, inversionSeqToList_mem_inversionSeqs ρ⟩,
        left_inv := (inversionSeqsEquiv n).left_inv,
        right_inv := (inversionSeqsEquiv n).right_inv } := rfl

@[simp, grind =] theorem inversionSeqsEquiv_apply {n : ℕ}
    (e : {e : List ℕ // e ∈ inversionSeqs n}) (i : Fin n) :
    ((inversionSeqsEquiv n e) i : ℕ) =
      e.1[i.1]'(by rw [(mem_inversionSeqs.mp e.2).1]; exact i.isLt) := rfl

@[simp, grind =] theorem inversionSeqsEquiv_symm_apply {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    (((inversionSeqsEquiv n).symm ρ : {e : List ℕ // e ∈ inversionSeqs n}) : List ℕ) =
      inversionSeqToList ρ := rfl

@[simp, grind =] theorem inversionSeqToList_inversionSeqsEquiv {n : ℕ}
    (e : {e : List ℕ // e ∈ inversionSeqs n}) :
    inversionSeqToList (inversionSeqsEquiv n e) = e.1 :=
  congrArg Subtype.val ((inversionSeqsEquiv n).symm_apply_apply e)

/-- The Lehmer-variant bijection from `Equiv.Perm (Fin n)` to `Combinatorics.InversionSequence n`
obtained by composing `permEquivInversionSeq` with `inversionSeqsEquiv`. -/
noncomputable def permEquivCanonicalInversionSeq (n : ℕ) :
    Equiv.Perm (Fin n) ≃ Combinatorics.InversionSequence n :=
  (permEquivInversionSeq n).trans (inversionSeqsEquiv n)

theorem permEquivCanonicalInversionSeq_def (n : ℕ) :
    permEquivCanonicalInversionSeq n =
      (permEquivInversionSeq n).trans (inversionSeqsEquiv n) := rfl

theorem permEquivCanonicalInversionSeq_apply_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permEquivCanonicalInversionSeq n π = inversionSeqsEquiv n (permEquivInversionSeq n π) := rfl

theorem symm_permEquivCanonicalInversionSeq_eq {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    (permEquivCanonicalInversionSeq n).symm ρ =
      (permEquivInversionSeq n).symm ((inversionSeqsEquiv n).symm ρ) := rfl

@[simp, grind =] theorem permEquivCanonicalInversionSeq_apply_val {n : ℕ}
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ((permEquivCanonicalInversionSeq n π) i : ℕ) = permInversionEntry π i := by
  simp [permEquivCanonicalInversionSeq_apply_eq]

@[simp, grind =] theorem inversionSeqToList_permEquivCanonicalInversionSeq {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    inversionSeqToList (permEquivCanonicalInversionSeq n π) = permToInversionSeq π := by
  simp [permEquivCanonicalInversionSeq_apply_eq]

@[simp, grind =] theorem permToInversionSeq_symm_permEquivCanonicalInversionSeq {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    permToInversionSeq ((permEquivCanonicalInversionSeq n).symm ρ) = inversionSeqToList ρ := by
  simp [symm_permEquivCanonicalInversionSeq_eq]

/-- The Lehmer-variant bijection `permEquivCanonicalInversionSeq n` coincides with the canonical
bijection `Combinatorics.InversionSequence.permEquiv n`. -/
theorem permEquivCanonicalInversionSeq_eq_permEquiv (n : ℕ) :
    permEquivCanonicalInversionSeq n = Combinatorics.InversionSequence.permEquiv n := by
  ext π i
  rw [permEquivCanonicalInversionSeq_apply_val, Combinatorics.InversionSequence.permEquiv_apply,
    Combinatorics.InversionSequence.val_ofPerm, permInversionEntry_def]

/-- Under `permEquivCanonicalInversionSeq`, the permutation `51743862` maps to the canonical
inversion sequence `01023026`. -/
theorem permEquivCanonicalInversionSeq_example1Perm :
    permEquivCanonicalInversionSeq 8 example1Perm =
      Combinatorics.InversionSequence.ofBound ![0, 1, 0, 2, 3, 0, 2, 6] (by decide) := by
  apply inversionSeqToList_injective
  rw [inversionSeqToList_permEquivCanonicalInversionSeq, permToInversionSeq_example1Perm]
  decide

/-! ### 3. Pattern containment and avoidance on words, permutations, and inversion sequences -/

/-- A word `w : List α` contains a pattern word `p : List β` when there is a strictly increasing
index map `f : Fin p.length → Fin w.length` preserving all strict order comparisons. -/
def WordContains {α β : Type*} [LinearOrder α] [LinearOrder β] (w : List α) (p : List β) : Prop :=
  ∃ f : Fin p.length → Fin w.length, StrictMono f ∧
    ∀ i j : Fin p.length, (w[(f i).1] < w[(f j).1] ↔ p[i.1] < p[j.1])
/-- A word `w : List α` avoids a pattern word `p : List β` when it does not contain `p`. -/
def WordAvoids {α β : Type*} [LinearOrder α] [LinearOrder β] (w : List α) (p : List β) : Prop :=
  ¬ WordContains w p
theorem wordContains_def {α β : Type*} [LinearOrder α] [LinearOrder β]
    (w : List α) (p : List β) :
    WordContains w p ↔ ∃ f : Fin p.length → Fin w.length, StrictMono f ∧
      ∀ i j : Fin p.length, (w[(f i).1] < w[(f j).1] ↔ p[i.1] < p[j.1]) := Iff.rfl
theorem wordAvoids_def {α β : Type*} [LinearOrder α] [LinearOrder β]
    (w : List α) (p : List β) : WordAvoids w p ↔ ¬ WordContains w p := Iff.rfl
@[simp, grind =] theorem not_wordContains_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} : ¬ WordContains w p ↔ WordAvoids w p := Iff.rfl
@[simp, grind =] theorem not_wordAvoids_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} : ¬ WordAvoids w p ↔ WordContains w p := not_not

private lemma sublist_exists_strictMono {α : Type*} {u w : List α} (h : u <+ w) :
    ∃ g : Fin u.length → Fin w.length, StrictMono g ∧ ∀ i : Fin u.length, w[(g i).1] = u[i.1] := by
  induction h with
  | slnil => exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | cons a _ ih =>
    rcases ih with ⟨g, hg, hval⟩
    exact ⟨fun i ↦ (g i).succ, fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr (hg hij),
      fun i ↦ by simpa using hval i⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨g, hg, hval⟩; let g' : Fin _ → Fin _ := Fin.cons 0 (fun i ↦ (g i).succ)
    refine ⟨g', fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases
      · exact absurd hij (lt_irrefl _)
      · exact Fin.succ_pos _
      · exact absurd hij (not_lt_of_gt (Fin.succ_pos _))
      · exact Fin.succ_lt_succ_iff.mpr (hg (Fin.succ_lt_succ_iff.mp hij))
    · cases i using Fin.cases with | zero => rfl | succ i => simpa [g'] using hval i

private lemma strictMono_exists_sublist {α : Type*} (w : List α) {k : ℕ}
    (f : Fin k → Fin w.length) (hf : StrictMono f) :
    List.ofFn (fun i : Fin k ↦ w[(f i).1]) <+ w := by
  induction w generalizing k with
  | nil => cases k with | zero => simp | succ _ => exact Fin.elim0 (f 0)
  | cons a w ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases h0 : f 0 = 0
      · have hpos : ∀ i : Fin k, 0 < f i.succ := fun i ↦ h0 ▸ hf (Fin.succ_pos i)
        let g : Fin k → Fin w.length := fun i ↦ (f i.succ).pred (Fin.pos_iff_ne_zero.mp (hpos i))
        have hg_eq : ∀ i : Fin k, (g i).succ = f i.succ := fun i ↦ Fin.succ_pred _ _
        have hg_sm : StrictMono g := fun i j hij ↦ by
          rw [← Fin.succ_lt_succ_iff, hg_eq, hg_eq]; exact hf (Fin.succ_lt_succ_iff.mpr hij)
        have ht : (fun i : Fin k ↦ (a :: w)[(f i.succ).1]) = fun i ↦ w[(g i).1] := funext fun i ↦
          by have hv : (f i.succ).1 = (g i).1 + 1 := congrArg Fin.val (hg_eq i).symm; simp [hv]
        rw [List.ofFn_succ, show (a :: w)[(f 0).1] = a by simp [h0], ht]
        exact (ih g hg_sm).cons_cons a
      · have hpos : ∀ i : Fin (k + 1), 0 < f i := fun i ↦
          lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h0) (hf.monotone (Fin.zero_le i))
        let g : Fin (k + 1) → Fin w.length := fun i ↦ (f i).pred (Fin.pos_iff_ne_zero.mp (hpos i))
        have hg_eq : ∀ i : Fin (k + 1), (g i).succ = f i := fun i ↦ Fin.succ_pred _ _
        have hg_sm : StrictMono g := fun i j hij ↦ by
          rw [← Fin.succ_lt_succ_iff, hg_eq, hg_eq]; exact hf hij
        have ht : (fun i : Fin (k + 1) ↦ (a :: w)[(f i).1]) = fun i ↦ w[(g i).1] := funext fun i ↦
          by have hv : (f i).1 = (g i).1 + 1 := congrArg Fin.val (hg_eq i).symm; simp [hv]
        rw [ht]; exact (ih g hg_sm).cons a

/-- Sublist characterization of `WordContains`. -/
theorem wordContains_iff_sublist_or_indices {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} :
    WordContains w p ↔
      ∃ u : List α, u <+ w ∧ ∃ hlen : u.length = p.length,
        ∀ i j : Fin p.length, u[i.1]'(by omega) < u[j.1]'(by omega) ↔ p[i.1] < p[j.1] := by
  refine ⟨fun ⟨f, hf, hord⟩ ↦ ⟨List.ofFn (fun i : Fin p.length ↦ w[(f i).1]),
    strictMono_exists_sublist w f hf, by simp, fun i j ↦ by simpa using hord i j⟩, ?_⟩
  rintro ⟨u, hsub, hlen, hord⟩; obtain ⟨g, hg, hval⟩ := sublist_exists_strictMono hsub
  refine ⟨fun i ↦ g (i.cast hlen.symm), fun _ _ hij ↦ hg hij, fun i j ↦ ?_⟩
  rw [hval (i.cast hlen.symm), hval (j.cast hlen.symm)]; exact hord i j

instance instDecidableWordContains {α β : Type*} [LinearOrder α] [LinearOrder β]
    (w : List α) (p : List β) : Decidable (WordContains w p) :=
  decidable_of_iff
    (∃ u ∈ List.sublistsLen p.length w,
      ∀ i j : Fin p.length, ∀ (_ : i.1 < u.length) (_ : j.1 < u.length),
        (u[i.1] < u[j.1] ↔ p[i.1] < p[j.1]))
    (by
      rw [wordContains_iff_sublist_or_indices]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, (List.mem_sublistsLen.mp hu).1, (List.mem_sublistsLen.mp hu).2,
        fun i j ↦ h i j (by have := (List.mem_sublistsLen.mp hu).2; omega)
          (by have := (List.mem_sublistsLen.mp hu).2; omega)⟩,
        fun ⟨u, hs, hl, h⟩ ↦ ⟨u, List.mem_sublistsLen.mpr ⟨hs, hl⟩, fun i j _ _ ↦ h i j⟩⟩)
instance instDecidableWordAvoids {α β : Type*} [LinearOrder α] [LinearOrder β]
    (w : List α) (p : List β) : Decidable (WordAvoids w p) :=
  inferInstanceAs (Decidable (¬ WordContains w p))
@[simp] theorem wordContains_nil {α β : Type*} [LinearOrder α] [LinearOrder β]
    (w : List α) : WordContains w ([] : List β) :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
@[simp] theorem not_wordAvoids_nil {α β : Type*} [LinearOrder α] [LinearOrder β]
    (w : List α) : ¬ WordAvoids w ([] : List β) := not_wordAvoids_iff.mpr (wordContains_nil w)
@[simp] theorem wordContains_self {α : Type*} [LinearOrder α] (w : List α) :
    WordContains w w := ⟨id, strictMono_id, fun _ _ ↦ Iff.rfl⟩
theorem WordContains.length_le {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} (h : WordContains w p) : p.length ≤ w.length := by
  rcases h with ⟨f, hf, _⟩; simpa using Fintype.card_le_of_injective f hf.injective
theorem wordAvoids_of_length_lt {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} (h : w.length < p.length) : WordAvoids w p :=
  fun hc ↦ not_le_of_gt h hc.length_le
theorem WordContains.trans {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    {w : List α} {u : List β} {p : List γ}
    (hwu : WordContains w u) (hup : WordContains u p) : WordContains w p := by
  rcases hwu with ⟨f, hf, hford⟩; rcases hup with ⟨g, hg, hgord⟩
  exact ⟨f ∘ g, hf.comp hg, fun i j ↦ (hford (g i) (g j)).trans (hgord i j)⟩
theorem WordContains.mono_sublist {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u w : List α} {p : List β} (hsub : u <+ w) (hu : WordContains u p) : WordContains w p := by
  obtain ⟨g, hg, hval⟩ := sublist_exists_strictMono hsub; rcases hu with ⟨f, hf, hord⟩
  refine ⟨fun i ↦ g (f i), hg.comp hf, fun i j ↦ ?_⟩; rw [hval (f i), hval (f j)]; exact hord i j
theorem WordAvoids.sublist {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u w : List α} {p : List β} (hsub : u <+ w) (hw : WordAvoids w p) : WordAvoids u p :=
  fun hu ↦ hw (hu.mono_sublist hsub)
theorem WordAvoids.take {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} (hw : WordAvoids w p) (m : ℕ) : WordAvoids (w.take m) p :=
  WordAvoids.sublist (List.take_sublist m w) hw
theorem WordAvoids.drop {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} (hw : WordAvoids w p) (m : ℕ) : WordAvoids (w.drop m) p :=
  WordAvoids.sublist (List.drop_sublist m w) hw
theorem WordAvoids.of_prefix {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u w : List α} {p : List β} (hp : u <+: w) (hw : WordAvoids w p) : WordAvoids u p :=
  WordAvoids.sublist hp.sublist hw
theorem WordAvoids.of_suffix {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u w : List α} {p : List β} (hs : u <:+ w) (hw : WordAvoids w p) : WordAvoids u p :=
  WordAvoids.sublist hs.sublist hw
theorem WordAvoids.of_append_left {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w₁ w₂ : List α} {p : List β} (hw : WordAvoids (w₁ ++ w₂) p) : WordAvoids w₁ p :=
  WordAvoids.sublist (List.sublist_append_left w₁ w₂) hw
theorem WordAvoids.of_append_right {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w₁ w₂ : List α} {p : List β} (hw : WordAvoids (w₁ ++ w₂) p) : WordAvoids w₂ p :=
  WordAvoids.sublist (List.sublist_append_right w₁ w₂) hw

/-- Mapping a word by a function strictly monotone on its letters preserves `WordContains`. -/
theorem wordContains_map_iff_of_strictMonoOn {α γ β : Type*}
    [LinearOrder α] [LinearOrder γ] [LinearOrder β]
    {g : α → γ} {w : List α} (hg : ∀ x ∈ w, ∀ y ∈ w, x < y → g x < g y) (p : List β) :
    WordContains (w.map g) p ↔ WordContains w p := by
  have hiff : ∀ x ∈ w, ∀ y ∈ w, (g x < g y ↔ x < y) := fun x hx y hy ↦
    ⟨fun hlt ↦ by
      rcases lt_trichotomy x y with h | rfl | h
      · exact h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hg y hy x hx h) (not_lt_of_gt hlt), hg x hx y hy⟩
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i ↦ ⟨(f i).1, by simpa using (f i).isLt⟩, fun _ _ hij ↦ hf hij, fun i j ↦ ?_⟩
    have hi : (f i).1 < w.length := by simpa using (f i).isLt
    have hj : (f j).1 < w.length := by simpa using (f j).isLt
    rw [← hiff w[(f i).1] (List.getElem_mem hi) w[(f j).1] (List.getElem_mem hj)]
    simpa using hord i j
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i ↦ ⟨(f i).1, by simp [(f i).isLt]⟩, fun _ _ hij ↦ hf hij, fun i j ↦ ?_⟩
    simp only [List.getElem_map]
    rw [hiff w[(f i).1] (List.getElem_mem (f i).isLt) w[(f j).1] (List.getElem_mem (f j).isLt)]
    exact hord i j
theorem wordAvoids_map_iff_of_strictMonoOn {α γ β : Type*}
    [LinearOrder α] [LinearOrder γ] [LinearOrder β]
    {g : α → γ} {w : List α} (hg : ∀ x ∈ w, ∀ y ∈ w, x < y → g x < g y) (p : List β) :
    WordAvoids (w.map g) p ↔ WordAvoids w p := (wordContains_map_iff_of_strictMonoOn hg p).not
theorem wordContains_map_iff {α γ β : Type*} [LinearOrder α] [LinearOrder γ] [LinearOrder β]
    {g : α → γ} (hg : StrictMono g) (w : List α) (p : List β) :
    WordContains (w.map g) p ↔ WordContains w p :=
  wordContains_map_iff_of_strictMonoOn (fun _ _ _ _ h ↦ hg h) p
theorem wordAvoids_map_iff {α γ β : Type*} [LinearOrder α] [LinearOrder γ] [LinearOrder β]
    {g : α → γ} (hg : StrictMono g) (w : List α) (p : List β) :
    WordAvoids (w.map g) p ↔ WordAvoids w p := (wordContains_map_iff hg w p).not
/-- Mapping the pattern word by a strictly monotone function preserves `WordContains`. -/
theorem wordContains_map_right_iff {α β δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder δ]
    {g : β → δ} (hg : StrictMono g) (w : List α) (p : List β) :
    WordContains w (p.map g) ↔ WordContains w p :=
  ⟨fun ⟨f, hf, hord⟩ ↦ ⟨fun i ↦ f ⟨i.1, by simp [i.isLt]⟩, fun _ _ hij ↦ hf hij, fun i j ↦
      by simpa [hg.lt_iff_lt] using hord ⟨i.1, by simp [i.isLt]⟩ ⟨j.1, by simp [j.isLt]⟩⟩,
   fun ⟨f, hf, hord⟩ ↦ ⟨fun i ↦ f ⟨i.1, by simpa using i.isLt⟩, fun _ _ hij ↦ hf hij, fun i j ↦
      by simpa [hg.lt_iff_lt] using hord ⟨i.1, by simpa using i.isLt⟩ ⟨j.1, by simpa using j.isLt⟩⟩⟩
theorem wordAvoids_map_right_iff {α β δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder δ]
    {g : β → δ} (hg : StrictMono g) (w : List α) (p : List β) :
    WordAvoids w (p.map g) ↔ WordAvoids w p := (wordContains_map_right_iff hg w p).not

/-! #### Explicit small-pattern index characterizations -/

private lemma fin3_strictMono_iff {n : ℕ} (f : Fin 3 → Fin n) :
    StrictMono f ↔ (f 0).1 < (f 1).1 ∧ (f 1).1 < (f 2).1 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma not_exists_idx3 {n : ℕ} {P : (i j k : ℕ) → i < j → j < k → k < n → Prop} :
    (¬ ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < n), P i j k hij hjk hk) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < n), ¬ P i j k hij hjk hk :=
  ⟨fun h i j k hij hjk hk hp ↦ h ⟨i, j, k, hij, hjk, hk, hp⟩,
   fun h ⟨i, j, k, hij, hjk, hk, hp⟩ ↦ h i j k hij hjk hk hp⟩

private lemma wordContains_triple_eq {α : Type*} [LinearOrder α] (w : List α) (a b c : ℕ) :
    WordContains w [a, b, c] ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        (w[i] < w[j] ↔ a < b) ∧ (w[j] < w[i] ↔ b < a) ∧
        (w[j] < w[k] ↔ b < c) ∧ (w[k] < w[j] ↔ c < b) ∧
        (w[i] < w[k] ↔ a < c) ∧ (w[k] < w[i] ↔ c < a) := by
  rw [wordContains_def]; constructor
  · rintro ⟨f, hf, hord⟩; obtain ⟨h01, h12⟩ := (fin3_strictMono_iff f).mp hf
    exact ⟨(f 0).1, (f 1).1, (f 2).1, h01, h12, (f 2).isLt, by simpa using hord 0 1,
      by simpa using hord 1 0, by simpa using hord 1 2, by simpa using hord 2 1,
      by simpa using hord 0 2, by simpa using hord 2 0⟩
  · rintro ⟨i, j, k, hij, hjk, hk, h01, h10, h12, h21, h02, h20⟩
    let f : Fin 3 → Fin w.length := ![(⟨i, by omega⟩ : Fin w.length), ⟨j, by omega⟩, ⟨k, hk⟩]
    refine ⟨f, (fin3_strictMono_iff f).mpr ⟨hij, hjk⟩, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s <;> simp [f, h01, h10, h12, h21, h02, h20]

theorem wordContains_10_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([1, 0] : List ℕ) ↔
      ∃ (i j : ℕ) (hij : i < j) (hj : j < w.length), w[j] < w[i] := by
  rw [wordContains_def]
  refine ⟨fun ⟨f, hf, hord⟩ ↦ ⟨(f 0).1, (f 1).1, hf (by decide), (f 1).isLt,
    by simpa using (hord 1 0).mpr (by decide)⟩, fun ⟨i, j, hij, hj, hlt⟩ ↦ ?_⟩
  let f : Fin 2 → Fin w.length := ![(⟨i, by omega⟩ : Fin w.length), ⟨j, hj⟩]
  refine ⟨f, Fin.strictMono_iff_lt_succ.mpr fun r ↦ by fin_cases r; exact hij, fun r s ↦ ?_⟩
  fin_cases r <;> fin_cases s <;> simp [f, hlt, not_lt_of_gt hlt]

theorem wordAvoids_10_iff_pairwise_le {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([1, 0] : List ℕ) ↔ w.Pairwise (· ≤ ·) := by
  rw [wordAvoids_def, wordContains_10_iff, List.pairwise_iff_getElem]
  exact ⟨fun h i j _ hj hij ↦ not_lt.mp fun hlt ↦ h ⟨i, j, hij, hj, hlt⟩,
    fun h ⟨i, j, hij, hj, hlt⟩ ↦ not_lt_of_ge (h i j (by omega) hj hij) hlt⟩

theorem wordContains_102_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([1, 0, 2] : List ℕ) ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        w[j] < w[i] ∧ w[i] < w[k] := by
  rw [wordContains_triple_eq]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨_, h10, _, _, h02, _⟩ ↦ ⟨h10.mpr (by decide), h02.mpr (by decide)⟩, fun ⟨hji, hik⟩ ↦ ?_⟩
  have hjk := hji.trans hik
  simp [hji, hik, hjk, not_lt_of_gt hji, not_lt_of_gt hik, not_lt_of_gt hjk]

theorem wordContains_120_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([1, 2, 0] : List ℕ) ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        w[k] < w[i] ∧ w[i] < w[j] := by
  rw [wordContains_triple_eq]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨h01, _, _, _, _, h20⟩ ↦ ⟨h20.mpr (by decide), h01.mpr (by decide)⟩, fun ⟨hki, hij⟩ ↦ ?_⟩
  have hkj := hki.trans hij
  simp [hki, hij, hkj, not_lt_of_gt hki, not_lt_of_gt hij, not_lt_of_gt hkj]

theorem wordAvoids_120_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([1, 2, 0] : List ℕ) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        ¬ (w[k] < w[i] ∧ w[i] < w[j]) :=
  (wordAvoids_def w _).trans (wordContains_120_iff.not.trans not_exists_idx3)

theorem wordContains_201_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([2, 0, 1] : List ℕ) ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        w[j] < w[k] ∧ w[k] < w[i] := by
  rw [wordContains_triple_eq]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨_, _, h12, _, _, h20⟩ ↦ ⟨h12.mpr (by decide), h20.mpr (by decide)⟩, fun ⟨hjk, hki⟩ ↦ ?_⟩
  have hji := hjk.trans hki
  simp [hjk, hki, hji, not_lt_of_gt hjk, not_lt_of_gt hki, not_lt_of_gt hji]

theorem wordAvoids_201_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([2, 0, 1] : List ℕ) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        ¬ (w[j] < w[k] ∧ w[k] < w[i]) :=
  (wordAvoids_def w _).trans (wordContains_201_iff.not.trans not_exists_idx3)

theorem wordContains_210_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([2, 1, 0] : List ℕ) ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        w[k] < w[j] ∧ w[j] < w[i] := by
  rw [wordContains_triple_eq]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨_, h10, _, h21, _, _⟩ ↦ ⟨h21.mpr (by decide), h10.mpr (by decide)⟩, fun ⟨hkj, hji⟩ ↦ ?_⟩
  have hki := hkj.trans hji
  simp [hkj, hji, hki, not_lt_of_gt hkj, not_lt_of_gt hji, not_lt_of_gt hki]

theorem wordAvoids_210_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([2, 1, 0] : List ℕ) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        ¬ (w[k] < w[j] ∧ w[j] < w[i]) :=
  (wordAvoids_def w _).trans (wordContains_210_iff.not.trans not_exists_idx3)

theorem wordContains_110_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([1, 1, 0] : List ℕ) ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        w[k] < w[i] ∧ w[i] = w[j] := by
  rw [wordContains_triple_eq]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨h01, h10, _, _, _, h20⟩ ↦ ⟨h20.mpr (by decide),
      le_antisymm (not_lt.mp (by simpa using h10)) (not_lt.mp (by simpa using h01))⟩,
     fun ⟨hki, hij_eq⟩ ↦ by have hkj := hij_eq ▸ hki; simp [hij_eq, hkj, not_lt_of_gt hkj]⟩

theorem wordAvoids_110_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([1, 1, 0] : List ℕ) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        ¬ (w[k] < w[i] ∧ w[i] = w[j]) :=
  (wordAvoids_def w _).trans (wordContains_110_iff.not.trans not_exists_idx3)

theorem wordContains_100_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([1, 0, 0] : List ℕ) ↔
      ∃ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        w[j] < w[i] ∧ w[j] = w[k] := by
  rw [wordContains_triple_eq]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨_, h10, h12, h21, _, _⟩ ↦ ⟨h10.mpr (by decide),
      le_antisymm (not_lt.mp (by simpa using h21)) (not_lt.mp (by simpa using h12))⟩,
     fun ⟨hji, hjk_eq⟩ ↦ by simp [← hjk_eq, hji, not_lt_of_gt hji]⟩

theorem wordAvoids_100_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([1, 0, 0] : List ℕ) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < w.length),
        ¬ (w[j] < w[i] ∧ w[j] = w[k]) :=
  (wordAvoids_def w _).trans (wordContains_100_iff.not.trans not_exists_idx3)

theorem wordContains_1010_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordContains w ([1, 0, 1, 0] : List ℕ) ↔
      ∃ (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length),
        w[j] < w[i] ∧ w[i] = w[k] ∧ w[j] = w[l] := by
  rw [wordContains_def]; constructor
  · rintro ⟨f, hf, hord⟩
    have h02 : ¬ w[(f 0).1] < w[(f 2).1] := by simpa using (hord 0 2).not.mpr (by decide)
    have h20 : ¬ w[(f 2).1] < w[(f 0).1] := by simpa using (hord 2 0).not.mpr (by decide)
    have h13 : ¬ w[(f 1).1] < w[(f 3).1] := by simpa using (hord 1 3).not.mpr (by decide)
    have h31 : ¬ w[(f 3).1] < w[(f 1).1] := by simpa using (hord 3 1).not.mpr (by decide)
    exact ⟨(f 0).1, (f 1).1, (f 2).1, (f 3).1, hf (by decide), hf (by decide), hf (by decide),
      (f 3).isLt, by simpa using (hord 1 0).mpr (by decide),
      le_antisymm (not_lt.mp h20) (not_lt.mp h02), le_antisymm (not_lt.mp h31) (not_lt.mp h13)⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, hji, hik, hjl⟩
    let f : Fin 4 → Fin w.length :=
      ![(⟨i, by omega⟩ : Fin w.length), ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨l, hl⟩]
    refine ⟨f, Fin.strictMono_iff_lt_succ.mpr fun r ↦ by fin_cases r <;> assumption, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s <;> simp [f, ← hik, ← hjl, hji, not_lt_of_gt hji]

theorem wordAvoids_1010_iff {α : Type*} [LinearOrder α] {w : List α} :
    WordAvoids w ([1, 0, 1, 0] : List ℕ) ↔
      ∀ (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length),
        ¬ (w[j] < w[i] ∧ w[i] = w[k] ∧ w[j] = w[l]) := by
  rw [wordAvoids_def, wordContains_1010_iff]
  exact ⟨fun h i j k l hij hjk hkl hl hc ↦ h ⟨i, j, k, l, hij, hjk, hkl, hl, hc⟩,
    fun h ⟨i, j, k, l, hij, hjk, hkl, hl, hc⟩ ↦ h i j k l hij hjk hkl hl hc⟩

theorem wordContains_decreasing_iff {α : Type*} [LinearOrder α] (d : ℕ) {w : List α} :
    WordContains w ((List.range (d + 1)).reverse) ↔
      ∃ f : Fin (d + 1) → Fin w.length, StrictMono f ∧ StrictAnti (fun r ↦ w[(f r).1]) := by
  rw [wordContains_def]; have hlen : ((List.range (d + 1)).reverse).length = d + 1 := by simp
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun r ↦ f (r.cast hlen.symm), fun _ _ hrs ↦ hf hrs, fun r s hrs ↦ ?_⟩
    have hrev : ((List.range (d + 1)).reverse)[s.1]'(by simp [s.isLt]) <
        ((List.range (d + 1)).reverse)[r.1]'(by simp [r.isLt]) := by
      simp only [List.getElem_reverse, List.length_range, List.getElem_range]; omega
    exact (hord (s.cast hlen.symm) (r.cast hlen.symm)).mpr hrev
  · rintro ⟨f, hf, hanti⟩
    refine ⟨fun r ↦ f (r.cast hlen), fun _ _ hrs ↦ hf hrs, fun r s ↦ ?_⟩
    rw [hanti.lt_iff_gt]
    have hr : r.1 < d + 1 := by simpa [hlen] using r.isLt
    have hs : s.1 < d + 1 := by simpa [hlen] using s.isLt
    simp only [List.getElem_reverse, List.length_range, List.getElem_range, Fin.lt_def,
      Fin.val_cast]; omega

/-! #### Bridges to `List.AvoidsWordPattern`, `PatternPerm`, `Equiv.Perm`, and pattern classes -/

/-- Word avoidance `WordAvoids w p` is equivalent to `List.AvoidsWordPattern p w`. -/
theorem wordAvoids_iff_avoidsWordPattern {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {p : List β} : WordAvoids w p ↔ List.AvoidsWordPattern p w := by
  rw [wordAvoids_def, wordContains_def, List.avoidsWordPattern_iff_forall]
  constructor
  · intro h f hiso
    apply h
    refine ⟨f, f.strictMono, fun i j ↦ ?_⟩
    simpa [List.get_eq_getElem] using (isOrderIsomorphic_def _ _).mp hiso i j
  · rintro h ⟨f, hf, hord⟩
    refine h (OrderEmbedding.ofStrictMono f hf) ((isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_)
    simpa [List.get_eq_getElem] using hord i j

/-- Avoiding every word in `R` under `WordAvoids` is equivalent to `List.AvoidsWordPatternSet R`. -/
theorem forall_wordAvoids_iff_avoidsWordPatternSet {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {R : Finset (List β)} :
    (∀ p ∈ R, WordAvoids w p) ↔ List.AvoidsWordPatternSet R w := by
  rw [List.avoidsWordPatternSet_def]
  exact ⟨fun h p hp ↦ wordAvoids_iff_avoidsWordPattern.mp (h p hp),
    fun h p hp ↦ wordAvoids_iff_avoidsWordPattern.mpr (h p hp)⟩

theorem perm_containsPattern_iff_wordContains {n : ℕ} (π : Equiv.Perm (Fin n))
    (σ : PatternPerm) :
    π.ContainsPattern σ ↔ WordContains (List.ofFn π) (List.ofFn σ.perm) := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding, wordContains_def]
  constructor
  · rintro ⟨e, hiso⟩
    refine ⟨fun i ↦ ⟨(e ⟨i.1, by simpa using i.isLt⟩).1, by simp⟩,
      fun _ _ hij ↦ e.strictMono hij, fun i j ↦ ?_⟩
    simpa using (isOrderIsomorphic_def _ _).mp hiso
      ⟨i.1, by simpa using i.isLt⟩ ⟨j.1, by simpa using j.isLt⟩
  · rintro ⟨f, hf, hord⟩
    let g : Fin σ.size → Fin n := fun i ↦ ⟨(f ⟨i.1, by simp [i.isLt]⟩).1,
      by simpa using (f ⟨i.1, by simp [i.isLt]⟩).isLt⟩
    refine ⟨OrderEmbedding.ofStrictMono g (fun _ _ hij ↦ hf hij),
      (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_⟩
    change π (g i) < π (g j) ↔ σ.perm i < σ.perm j
    simpa [g] using hord ⟨i.1, by simp [i.isLt]⟩ ⟨j.1, by simp [j.isLt]⟩

theorem perm_avoidsPattern_iff_wordAvoids {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    π.AvoidsPattern σ ↔ WordAvoids (List.ofFn π) (List.ofFn σ.perm) := by
  rw [Equiv.Perm.avoidsPattern_iff, perm_containsPattern_iff_wordContains, not_wordContains_iff]
theorem perm_avoidsPattern_perm231_iff_wordAvoids_120 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.AvoidsPattern PatternPerm.perm231 ↔ WordAvoids (List.ofFn π) ([1, 2, 0] : List ℕ) := by
  have hm : (List.ofFn PatternPerm.perm231.perm).map Fin.val = [1, 2, 0] := by decide
  rw [perm_avoidsPattern_iff_wordAvoids, ← hm, wordAvoids_map_right_iff Fin.val_strictMono]
theorem perm_avoidsPattern_perm213_iff_wordAvoids_102 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.AvoidsPattern PatternPerm.perm213 ↔ WordAvoids (List.ofFn π) ([1, 0, 2] : List ℕ) := by
  have hm : (List.ofFn PatternPerm.perm213.perm).map Fin.val = [1, 0, 2] := by decide
  rw [perm_avoidsPattern_iff_wordAvoids, ← hm, wordAvoids_map_right_iff Fin.val_strictMono]
theorem perm_avoidsPattern_perm312_iff_wordAvoids_201 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.AvoidsPattern PatternPerm.perm312 ↔ WordAvoids (List.ofFn π) ([2, 0, 1] : List ℕ) := by
  have hm : (List.ofFn PatternPerm.perm312.perm).map Fin.val = [2, 0, 1] := by decide
  rw [perm_avoidsPattern_iff_wordAvoids, ← hm, wordAvoids_map_right_iff Fin.val_strictMono]
theorem perm_avoidsPattern_perm321_iff_wordAvoids_210 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.AvoidsPattern PatternPerm.perm321 ↔ WordAvoids (List.ofFn π) ([2, 1, 0] : List ℕ) := by
  have hm : (List.ofFn PatternPerm.perm321.perm).map Fin.val = [2, 1, 0] := by decide
  rw [perm_avoidsPattern_iff_wordAvoids, ← hm, wordAvoids_map_right_iff Fin.val_strictMono]

/-- A permutation class is a downset of `PatternPerm` under the pattern containment order. -/
def IsPermClass (C : Set PatternPerm) : Prop := IsLowerSet C
theorem isPermClass_def (C : Set PatternPerm) : IsPermClass C ↔ IsLowerSet C := Iff.rfl
@[simp, grind =] theorem isPermClass_iff {C : Set PatternPerm} :
    IsPermClass C ↔ ∀ ⦃σ π : PatternPerm⦄, σ ≤ π → π ∈ C → σ ∈ C :=
  ⟨fun h _ _ hle hπ ↦ h hle hπ, fun h _ _ hle hπ ↦ h hle hπ⟩
/-- The avoidance class `Av(B)` of all permutations avoiding every element of `B`. -/
def permAv (B : Set PatternPerm) : Set PatternPerm := {π | ∀ β ∈ B, π.Avoids β}
theorem permAv_def (B : Set PatternPerm) : permAv B = {π | ∀ β ∈ B, π.Avoids β} := rfl
@[simp, grind =] theorem mem_permAv {B : Set PatternPerm} {π : PatternPerm} :
    π ∈ permAv B ↔ ∀ β ∈ B, π.Avoids β := Iff.rfl
theorem isPermClass_permAv (B : Set PatternPerm) : IsPermClass (permAv B) :=
  fun _ _ hle hπ β hβ ↦ (hπ β hβ).anti_left hle
/-- `B` is the basis of a permutation class `C`. -/
def IsPermBasis (B C : Set PatternPerm) : Prop :=
  IsPermClass C ∧ C = permAv B ∧ B = {β | Minimal (· ∉ C) β}
theorem isPermBasis_def (B C : Set PatternPerm) :
    IsPermBasis B C ↔ IsPermClass C ∧ C = permAv B ∧ B = {β | Minimal (· ∉ C) β} := Iff.rfl

theorem IsPermClass.eq_permAv_minimal {C : Set PatternPerm} (hC : IsPermClass C) :
    C = permAv {β | Minimal (· ∉ C) β} := by
  have hmin_ex : ∀ m : ℕ, ∀ σ : PatternPerm, σ.size = m → σ ∉ C →
      ∃ β, Minimal (· ∉ C) β ∧ β ≤ σ := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro σ hsz hσ; by_cases hmin : ∀ τ : PatternPerm, τ < σ → τ ∈ C
      · refine ⟨σ, ⟨hσ, fun τ hτ hle ↦ ?_⟩, le_rfl⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact absurd (hmin τ hlt) hτ
        · exact le_rfl
      · push Not at hmin; rcases hmin with ⟨τ, hlt, hτ⟩
        obtain ⟨β, hβ, hβτ⟩ := ih τ.size (hsz ▸ PatternPerm.size_lt_of_lt hlt) τ rfl hτ
        exact ⟨β, hβ, hβτ.trans hlt.le⟩
  ext π; simp only [mem_permAv, Set.mem_ofPred_eq, PatternPerm.avoids_iff]
  refine ⟨fun hπ β hβ hle ↦ hβ.prop (hC hle hπ), fun h ↦ ?_⟩
  by_contra hπ; obtain ⟨β, hβ, hle⟩ := hmin_ex π.size π rfl hπ; exact h β hβ hle

theorem IsPermClass.isPermBasis_minimal {C : Set PatternPerm} (hC : IsPermClass C) :
    IsPermBasis {β | Minimal (· ∉ C) β} C := ⟨hC, hC.eq_permAv_minimal, rfl⟩

/-- The class `𝐈(R)` of all inversion sequences avoiding every word in `R`. -/
def invSeqClass (R : Set (List ℕ)) : Set (List ℕ) :=
  {e | IsInversionSeq e ∧ ∀ p ∈ R, WordAvoids e p}
theorem invSeqClass_def (R : Set (List ℕ)) :
    invSeqClass R = {e | IsInversionSeq e ∧ ∀ p ∈ R, WordAvoids e p} := rfl
@[simp, grind =] theorem mem_invSeqClass {R : Set (List ℕ)} {e : List ℕ} :
    e ∈ invSeqClass R ↔ IsInversionSeq e ∧ ∀ p ∈ R, WordAvoids e p := Iff.rfl

/-- The finset `𝐈_n(R)` of all inversion sequences of length `n` avoiding every word in `R`. -/
def invSeqsAvoiding (n : ℕ) (R : Finset (List ℕ)) : Finset (List ℕ) :=
  (inversionSeqs n).filter fun e ↦ ∀ p ∈ R, WordAvoids e p
theorem invSeqsAvoiding_def (n : ℕ) (R : Finset (List ℕ)) :
    invSeqsAvoiding n R = (inversionSeqs n).filter fun e ↦ ∀ p ∈ R, WordAvoids e p := rfl
@[simp, grind =] theorem mem_invSeqsAvoiding {n : ℕ} {R : Finset (List ℕ)} {e : List ℕ} :
    e ∈ invSeqsAvoiding n R ↔ e.length = n ∧ IsInversionSeq e ∧ ∀ p ∈ R, WordAvoids e p := by
  simp only [invSeqsAvoiding, Finset.mem_filter, mem_inversionSeqs, and_assoc]

/-- The finset of canonical inversion sequences `ρ : Combinatorics.InversionSequence n` whose
underlying word `inversionSeqToList ρ` avoids every pattern in `R`. -/
def canonicalInvSeqsAvoiding (n : ℕ) (R : Finset (List ℕ)) :
    Finset (Combinatorics.InversionSequence n) :=
  Finset.univ.filter fun ρ ↦ ∀ p ∈ R, WordAvoids (inversionSeqToList ρ) p

theorem canonicalInvSeqsAvoiding_def (n : ℕ) (R : Finset (List ℕ)) :
    canonicalInvSeqsAvoiding n R =
      Finset.univ.filter fun ρ ↦ ∀ p ∈ R, WordAvoids (inversionSeqToList ρ) p := rfl

@[simp, grind =] theorem mem_canonicalInvSeqsAvoiding {n : ℕ} {R : Finset (List ℕ)}
    {ρ : Combinatorics.InversionSequence n} :
    ρ ∈ canonicalInvSeqsAvoiding n R ↔ ∀ p ∈ R, WordAvoids (inversionSeqToList ρ) p := by
  simp only [canonicalInvSeqsAvoiding, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Explicit equivalence between list-based `R`-avoiding inversion sequences
`{e // e ∈ invSeqsAvoiding n R}` and canonical dependent inversion sequences
`{ρ // ρ ∈ canonicalInvSeqsAvoiding n R}`. -/
def invSeqsAvoidingEquivCanonical (n : ℕ) (R : Finset (List ℕ)) :
    {e : List ℕ // e ∈ invSeqsAvoiding n R} ≃
      {ρ : Combinatorics.InversionSequence n // ρ ∈ canonicalInvSeqsAvoiding n R} where
  toFun e :=
    ⟨inversionSeqsEquiv n ⟨e.1, (Finset.mem_filter.mp e.2).1⟩,
      mem_canonicalInvSeqsAvoiding.mpr (by
        simpa only [inversionSeqToList_inversionSeqsEquiv] using (Finset.mem_filter.mp e.2).2)⟩
  invFun ρ :=
    ⟨inversionSeqToList ρ.1,
      mem_invSeqsAvoiding.mpr
        ⟨length_inversionSeqToList ρ.1, isInversionSeq_inversionSeqToList ρ.1,
          mem_canonicalInvSeqsAvoiding.mp ρ.2⟩⟩
  left_inv e := by
    ext1
    exact inversionSeqToList_inversionSeqsEquiv ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
  right_inv ρ := by
    ext1
    exact (inversionSeqsEquiv n).apply_symm_apply ρ.1

@[simp, grind =] theorem coe_invSeqsAvoidingEquivCanonical (n : ℕ) (R : Finset (List ℕ))
    (e : {e : List ℕ // e ∈ invSeqsAvoiding n R}) :
    ((invSeqsAvoidingEquivCanonical n R e :
      {ρ : Combinatorics.InversionSequence n // ρ ∈ canonicalInvSeqsAvoiding n R}) :
        Combinatorics.InversionSequence n) =
      inversionSeqsEquiv n ⟨e.1, (Finset.mem_filter.mp e.2).1⟩ := rfl

@[simp, grind =] theorem coe_invSeqsAvoidingEquivCanonical_symm (n : ℕ) (R : Finset (List ℕ))
    (ρ : {ρ : Combinatorics.InversionSequence n // ρ ∈ canonicalInvSeqsAvoiding n R}) :
    (((invSeqsAvoidingEquivCanonical n R).symm ρ : {e : List ℕ // e ∈ invSeqsAvoiding n R}) :
      List ℕ) = inversionSeqToList ρ.1 := rfl

@[simp] theorem card_canonicalInvSeqsAvoiding (n : ℕ) (R : Finset (List ℕ)) :
    (canonicalInvSeqsAvoiding n R).card = (invSeqsAvoiding n R).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (invSeqsAvoidingEquivCanonical n R)).symm

/-- `invSeqsAvoiding n R` equals the `List.AvoidsWordPatternSet R` filter of `inversionSeqs n`. -/
theorem invSeqsAvoiding_eq_filter_avoidsWordPatternSet (n : ℕ) (R : Finset (List ℕ)) :
    invSeqsAvoiding n R = (inversionSeqs n).filter (List.AvoidsWordPatternSet R) := by
  ext e
  simp only [invSeqsAvoiding_def, Finset.mem_filter, forall_wordAvoids_iff_avoidsWordPatternSet]

/-- `canonicalInvSeqsAvoiding n R` equals the `List.AvoidsWordPatternSet R` filter of
`Finset.univ : Finset (Combinatorics.InversionSequence n)`. -/
theorem canonicalInvSeqsAvoiding_eq_filter_avoidsWordPatternSet (n : ℕ) (R : Finset (List ℕ)) :
    canonicalInvSeqsAvoiding n R =
      Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
        List.AvoidsWordPatternSet R (inversionSeqToList ρ) := by
  ext ρ
  simp only [canonicalInvSeqsAvoiding_def, Finset.mem_filter,
    forall_wordAvoids_iff_avoidsWordPatternSet]

theorem example3_perm_contains_312 : WordContains [2, 4, 1, 5, 6, 3] [3, 1, 2] := by decide
theorem example3_perm_avoids_321 : WordAvoids [2, 4, 1, 5, 6, 3] [3, 2, 1] := by decide
/-- The concrete length-6 permutation `241563` (0-indexed as `![1, 3, 0, 4, 5, 2]`). -/
def example3Perm : Equiv.Perm (Fin 6) where
  toFun := ![1, 3, 0, 4, 5, 2]
  invFun := ![2, 0, 5, 1, 3, 4]
  left_inv := by decide
  right_inv := by decide
@[simp, grind =] theorem example3Perm_apply (i : Fin 6) :
    example3Perm i = (![1, 3, 0, 4, 5, 2] : Fin 6 → Fin 6) i := rfl
theorem example3Perm_contains_312 : example3Perm.ContainsPattern PatternPerm.perm312 := by decide
theorem example3Perm_avoids_321 : example3Perm.AvoidsPattern PatternPerm.perm321 := by decide
theorem list_ofFn_example3Perm : List.ofFn example3Perm = [1, 3, 0, 4, 5, 2] := by decide
theorem example3_isInversionSeq : IsInversionSeq [0, 0, 2, 1, 1, 0, 4] := by decide
theorem example3_invSeq_contains_1002 :
    WordContains [0, 0, 2, 1, 1, 0, 4] [1, 0, 0, 2] := by decide
theorem example3_invSeq_avoids_201 : WordAvoids [0, 0, 2, 1, 1, 0, 4] [2, 0, 1] := by decide

end Papers.arxiv_2401_06662

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Core Permutation, Mesh Pattern, Consequence, and Marked Mesh Pattern Definitions

Foundational definitions and structural APIs under standard Lean axioms for finite permutations of
all lengths (including the empty permutation `epsilon`), flattening and subpermutations, classical
pattern containment, Brändén–Claesson mesh patterns with grid-box maps and maximal allowed shadings,
set-level mesh avoidance and permutation classes, the mesh-pattern consequence preorder used in
`BiSC`, and Ulfarsson marked mesh patterns.

## Main declarations

- **Finite permutations**: `FinPerm`, `epsilon`, `ofPerm`, `permsOfLen`, `permsLe`,
  `FinPerm.toPatternPerm`, `ofPatternPerm`, `ofOneLine`, `flattenTuple`, `orderEmbeddings`,
  `FinPerm.subpermAt`, `FinPerm.subpermFinset`, `subwordFinsetsLe`, `subwordIndicesLe`,
  `ContainsClassical`, `AvoidsClassical`.
- **Mesh patterns and avoidance**: `MeshPattern`, `mkMesh`, `classicalMesh`, `fullMesh`,
  `IsClassicalMesh`, `IsFullyShadedMesh`, `gridBox`, `gridBox_fst_val`, `gridBox_snd_val`,
  `gridBox_fst_eq_iff`, `gridBox_snd_eq_iff`, `occupiedBoxes`, `maxShading`, `IsMeshOccurrence`,
  `isMeshOccurrence_iff_subset_maxShading`, `ContainsMesh`, `AvoidsMesh`, `avoidsSet`, `avoidsLe`,
  `avoidsFinsetLe`, `IsMeshBasis`, `IsPermutationClass`, `isPermutationClass_iff_hereditary`.
- **Mesh-pattern consequence**: `boxOfRefinement`, `IsMeshConsequence`,
  `ContainsMesh.of_isMeshConsequence`, `IsMeshConsequence.trans`.
- **Marked mesh patterns**: `MarkedMeshPattern`, `mkBoxFinset`, `mkMarkedMesh`,
  `IsMarkedMeshOccurrence`, `ContainsMarkedMesh`, `AvoidsMarkedMesh`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`):
- Section 1 (lines 147–170): `FinPerm`, `epsilon`, `ofOneLine`, `flattenTuple`, `ContainsClassical`,
  `AvoidsClassical`, `avoidsSet`, `avoidsLe`.
- Section 2 (`\label{sec:grim}`, lines 199–288): `MeshPattern`, `IsMeshBasis`,
  `IsPermutationClass`.
- Section 2.1 (lines 356–381, 426–446): `subwordIndicesLe`, `gridBox`, `maxShading`,
  `boxOfRefinement`, `IsMeshConsequence`, `ContainsMesh.of_isMeshConsequence`.
- Preamble & Section 2.2 (lines 24–66, 561–572) and `patternmacros.tex` (lines 44–51, 169–183):
  `MarkedMeshPattern`, `IsMarkedMeshOccurrence`, `ContainsMarkedMesh`, `AvoidsMarkedMesh`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

/-! ### 1. Finite Permutations of All Lengths (`FinPerm`) -/

/-- A finite permutation of arbitrary length `len : ℕ` (including `0`), as a bijection on
`Fin len`. -/
@[ext]
structure FinPerm where
  /-- The length (number of elements) of the permutation. -/
  len : ℕ
  /-- The underlying bijection on `Fin len`. -/
  perm : Equiv.Perm (Fin len)

/-- Extensionality for `FinPerm` given equal lengths and pointwise equal values. -/
theorem FinPerm.eq_of_len_eq {σ π : FinPerm} (hlen : σ.len = π.len)
    (hperm : ∀ i : Fin σ.len, (σ.perm i).val = (π.perm (i.cast hlen)).val) : σ = π := by
  cases σ; cases π; dsimp at hlen; subst hlen; congr 1; ext i; exact hperm i

instance instDecidableEqFinPerm : DecidableEq FinPerm := fun σ π ↦
  if hlen : σ.len = π.len then
    decidable_of_iff
      ((List.finRange σ.len).all fun i ↦ (σ.perm i).val == (π.perm (i.cast hlen)).val)
      ⟨fun h ↦ FinPerm.eq_of_len_eq hlen fun i ↦ by
         simpa using List.all_eq_true.mp h i (List.mem_finRange i),
       fun h ↦ by subst h; simp⟩
  else isFalse (fun h ↦ hlen (congrArg FinPerm.len h))

/-- The unique empty permutation `ε` of length `0`. -/
def epsilon : FinPerm := ⟨0, 1⟩
/-- Wrap an `Equiv.Perm (Fin n)` as a `FinPerm` of length `n`. -/
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : FinPerm := ⟨n, σ⟩

@[simp, grind =] theorem len_epsilon : epsilon.len = 0 := rfl
@[simp, grind =] theorem perm_epsilon : epsilon.perm = 1 := rfl
@[simp, grind =] theorem len_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (ofPerm σ).len = n := rfl
@[simp, grind =] theorem perm_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (ofPerm σ).perm = σ := rfl
@[simp, grind =] theorem ofPerm_perm (π : FinPerm) : ofPerm π.perm = π := rfl

/-- `ofPerm` is injective at every fixed length `n`. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (@ofPerm n) := fun _ _ h ↦ by injection h

@[simp] theorem eq_epsilon_iff_len_eq_zero {π : FinPerm} : π = epsilon ↔ π.len = 0 :=
  ⟨fun h ↦ h ▸ rfl, fun hlen ↦ by
    cases π with
    | mk n p => dsimp at hlen; subst hlen; exact congrArg (FinPerm.mk 0) (Subsingleton.elim p 1)⟩

/-- Kernel-computable list of all duplicate-free `k`-tuples in `Fin n`. -/
def FinPerm.nodupTuples (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (nodupTuples n k).flatMap fun l ↦ ((List.finRange n).filter (· ∉ l)).map (· :: l)

private lemma mem_nodupTuples {n k : ℕ} {l : List (Fin n)} :
    l ∈ FinPerm.nodupTuples n k ↔ l.length = k ∧ l.Nodup := by
  induction k generalizing l with
  | zero =>
    simp only [FinPerm.nodupTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ List.nodup_nil⟩, fun h ↦ h.1⟩
  | succ k ih =>
    simp only [FinPerm.nodupTuples, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, true_and]
    refine ⟨fun ⟨t, ht, x, hx, hEq⟩ ↦ ?_, fun ⟨hlen, hnd⟩ ↦ ?_⟩
    · subst hEq; rcases ih.mp ht with ⟨hl, hnd⟩; exact ⟨by simp [hl], List.nodup_cons.mpr ⟨hx, hnd⟩⟩
    · cases l with
      | nil => simp at hlen
      | cons x t => exact ⟨t, ih.mpr ⟨by simpa using hlen, (List.nodup_cons.mp hnd).2⟩,
          x, (List.nodup_cons.mp hnd).1, rfl⟩

/-- Construct a `FinPerm` of length `n` from a duplicate-free list `l : List (Fin n)` of length
`n`. -/
def FinPerm.ofFinList {n : ℕ} (l : List (Fin n)) (hlen : l.length = n) (hnd : l.Nodup) : FinPerm :=
  have htoF_inj : Function.Injective (fun i : Fin n ↦ l[i.val]'(by omega)) := fun _ _ hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hmem : ∀ j : Fin n, j ∈ l := fun j ↦ by
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective htoF_inj j; exact List.getElem_mem (by omega)
  ofPerm
    { toFun := fun i ↦ l[i.val]'(by omega)
      invFun := fun j ↦ ⟨l.idxOf j, (List.idxOf_lt_length_iff.mpr (hmem j)).trans_eq hlen⟩
      left_inv := fun i ↦ Fin.ext (hnd.idxOf_getElem i.val (by omega))
      right_inv := fun j ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem j)) }

/-- Kernel-computable finset of all permutations of exact length `n`. -/
def permsOfLen (n : ℕ) : Finset FinPerm :=
  ((FinPerm.nodupTuples n n).filterMap fun l ↦
    if h : l.length = n ∧ l.Nodup then some (FinPerm.ofFinList l h.1 h.2) else none).toFinset

@[simp, grind =] theorem mem_permsOfLen {n : ℕ} {π : FinPerm} :
    π ∈ permsOfLen n ↔ π.len = n := by
  simp only [permsOfLen, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨l, _, hEq⟩ ↦ ?_, fun hlen ↦ ?_⟩
  · split_ifs at hEq; cases hEq; rfl
  · cases π with | mk m σ =>
      dsimp at hlen; subst hlen
      let l : List (Fin m) := (List.finRange m).map σ
      have hlen_l : l.length = m := by simp [l]
      have hnd_l : l.Nodup := (List.nodup_finRange m).map σ.injective
      refine ⟨l, mem_nodupTuples.mpr ⟨hlen_l, hnd_l⟩, ?_⟩
      split_ifs with h
      · congr 1; refine FinPerm.eq_of_len_eq rfl fun i ↦ ?_
        have hi : i.val < m := i.isLt
        change (l[i.val]'(by omega)).val = (σ i).val
        simp only [l, List.getElem_map, List.getElem_finRange]; rfl
      · exact absurd ⟨hlen_l, hnd_l⟩ h

/-- Equivalence of `permsOfLen n` with the image of `Finset.univ : Finset (Equiv.Perm (Fin n))`. -/
theorem permsOfLen_eq_map_univ (n : ℕ) :
    permsOfLen n = Finset.univ.map ⟨@ofPerm n, ofPerm_injective n⟩ := by
  ext π; simp only [mem_permsOfLen, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  exact ⟨fun h ↦ by cases π; dsimp at h; subst h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ ↦ h ▸ rfl⟩

@[simp, grind =] theorem card_permsOfLen (n : ℕ) : (permsOfLen n).card = n.factorial := by
  rw [permsOfLen_eq_map_univ]; simp [Fintype.card_perm, Fintype.card_fin]
@[simp, grind =] theorem permsOfLen_zero : permsOfLen 0 = {epsilon} := by
  ext π; simp [eq_epsilon_iff_len_eq_zero]

/-- The finset of all permutations of length at most `n`. -/
def permsLe (n : ℕ) : Finset FinPerm :=
  (Finset.range (n + 1)).disjiUnion permsOfLen fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_permsOfLen.mp h₁).symm.trans (mem_permsOfLen.mp h₂))
@[simp, grind =] theorem mem_permsLe {n : ℕ} {π : FinPerm} : π ∈ permsLe n ↔ π.len ≤ n :=
  Finset.mem_disjiUnion.trans (by simp)

/-- Convert a nonempty `FinPerm` (`0 < π.len`) into a `PatternPerm`. -/
def FinPerm.toPatternPerm (π : FinPerm) (h : 0 < π.len) : PatternPerm :=
  PatternPerm.ofPerm h π.perm
/-- Embed a `PatternPerm` into `FinPerm`. -/
def ofPatternPerm (p : PatternPerm) : FinPerm := ⟨p.size, p.perm⟩

@[simp, grind =] theorem len_ofPatternPerm (p : PatternPerm) : (ofPatternPerm p).len = p.size := rfl
@[simp, grind =] theorem perm_ofPatternPerm (p : PatternPerm) :
    (ofPatternPerm p).perm = p.perm := rfl
@[simp, grind =] theorem size_toPatternPerm (π : FinPerm) (h : 0 < π.len) :
    (π.toPatternPerm h).size = π.len := rfl
@[simp, grind =] theorem perm_toPatternPerm (π : FinPerm) (h : 0 < π.len) :
    (π.toPatternPerm h).perm = π.perm := rfl
@[simp, grind =] theorem ofPatternPerm_toPatternPerm (π : FinPerm) (h : 0 < π.len) :
    ofPatternPerm (π.toPatternPerm h) = π := rfl
@[simp, grind =] theorem toPatternPerm_ofPatternPerm (p : PatternPerm)
    (h : 0 < (ofPatternPerm p).len := p.size_pos) : (ofPatternPerm p).toPatternPerm h = p := rfl

/-- `ofPatternPerm` is injective. -/
theorem ofPatternPerm_injective : Function.Injective ofPatternPerm := fun p q h ↦
  PatternPerm.eq_of_size_eq (congrArg FinPerm.len h) fun _ ↦ by cases p; cases q; cases h; rfl

/-- Construct a `FinPerm` from a duplicate-free 1-indexed list `l` with entries in
`{1, ..., l.length}` (mapping `[]` to `epsilon`). -/
def ofOneLine (l : List ℕ) (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hnodup : l.Nodup) : FinPerm :=
  let toF : Fin l.length → Fin l.length := fun i ↦
    ⟨l[i.val] - 1, by have := hmem l[i.val] (List.getElem_mem i.isLt); omega⟩
  have htoF_inj : Function.Injective toF := fun i j hij ↦ by
    have := hmem l[i.val] (List.getElem_mem i.isLt); have := hmem l[j.val] (List.getElem_mem j.isLt)
    have : l[i.val] - 1 = l[j.val] - 1 := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by omega))
  have hsucc_mem : ∀ j : Fin l.length, j.val + 1 ∈ l := fun j ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj j
    have := hmem l[i.val] (List.getElem_mem i.isLt)
    have : l[i.val] - 1 = j.val := congrArg Fin.val hi
    exact (show l[i.val] = j.val + 1 by omega) ▸ List.getElem_mem i.isLt
  ofPerm
    { toFun := toF
      invFun := fun j ↦ ⟨l.idxOf (j.val + 1), List.idxOf_lt_length_iff.mpr (hsucc_mem j)⟩
      left_inv := fun i ↦ Fin.ext <| by
        have := hmem l[i.val] (List.getElem_mem i.isLt)
        change l.idxOf (l[i.val] - 1 + 1) = i.val
        rw [show l[i.val] - 1 + 1 = l[i.val] by omega]; exact hnodup.idxOf_getElem i.val i.isLt
      right_inv := fun j ↦ Fin.ext <| by
        have hidx := List.idxOf_lt_length_iff.mpr (hsucc_mem j)
        change l[l.idxOf (j.val + 1)] - 1 = j.val; rw [List.getElem_idxOf hidx]; omega }

@[simp, grind =] theorem len_ofOneLine (l : List ℕ) (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length)
    (hnodup : l.Nodup) : (ofOneLine l hmem hnodup).len = l.length := rfl
@[grind =] theorem val_perm_ofOneLine (l : List ℕ) (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length)
    (hnodup : l.Nodup) (i : Fin l.length) :
    ((ofOneLine l hmem hnodup).perm i).val = l[i.val] - 1 := rfl
@[simp] theorem ofOneLine_nil : ofOneLine [] (by simp) List.nodup_nil = epsilon := by
  simp [eq_epsilon_iff_len_eq_zero]

/-- Flatten an injective tuple `f : Fin k → α` (including `k = 0`) into the unique `FinPerm` of
length `k` order-isomorphic to `f`. -/
def flattenTuple {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) : FinPerm :=
  let rk : Fin k → ℕ := fun i ↦ ((List.finRange k).filter (fun j ↦ decide (f j < f i))).length
  have hrk_lt : ∀ i, rk i < k := fun i ↦ by
    dsimp only [rk]; rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    have hss : ((List.finRange k).filter (fun j ↦ decide (f j < f i))).toFinset ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hi : i ∈ ((List.finRange k).filter (fun j ↦ decide (f j < f i))).toFinset :=
          h ▸ Finset.mem_univ i
        simp at hi⟩
    exact (Finset.card_lt_card hss).trans_eq (Finset.card_fin k)
  let toF : Fin k → Fin k := fun i ↦ ⟨rk i, hrk_lt i⟩
  have hrk_mono : ∀ a b : Fin k, f a < f b → rk a < rk b := fun a b hab ↦ by
    dsimp only [rk]
    have himp : ((List.finRange k).filter (fun j ↦ decide (f j < f a))).toFinset ⊂
        ((List.finRange k).filter (fun j ↦ decide (f j < f b))).toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and] at hx ⊢
        exact hx.trans hab, fun heq ↦ by
          have ha : a ∈ ((List.finRange k).filter (fun j ↦ decide (f j < f a))).toFinset :=
            heq ▸ by simp [hab]
          simp at ha⟩
    simpa only [List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)] using
      Finset.card_lt_card himp
  have htoF_inj : Function.Injective toF := fun i j hij ↦ by
    have hval : rk i = rk j := congrArg Fin.val hij
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact absurd (hrk_mono i j h) (by omega)
    · exact hf h
    · exact absurd (hrk_mono j i h) (by omega)
  have hfilt_pos : ∀ j : Fin k,
      0 < ((List.finRange k).filter (fun i ↦ decide (rk i = j.val))).length := fun j ↦ by
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective htoF_inj j
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_finRange i, decide_eq_true (congrArg Fin.val hi)⟩)
  ofPerm
    { toFun := toF
      invFun := fun j ↦ ((List.finRange k).filter (fun i ↦ decide (rk i = j.val)))[0]'(hfilt_pos j)
      left_inv := fun i ↦ htoF_inj <| Fin.ext <|
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos (toF i)))).2
      right_inv := fun j ↦ Fin.ext <|
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (hfilt_pos j))).2 }

@[simp, grind =] theorem len_flattenTuple {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) : (flattenTuple f hf).len = k := rfl
/-- Compatibility of `flattenTuple` with `PatternPerm.ofTuple` for `0 < k`. -/
theorem flattenTuple_eq_ofPatternPerm_ofTuple {k : ℕ} (hk : 0 < k) {α : Type*} [LinearOrder α]
    (f : Fin k → α) (hf : Function.Injective f) :
    flattenTuple f hf = ofPatternPerm (PatternPerm.ofTuple hk f hf) := rfl

/-- `flattenTuple f hf` is order-isomorphic to `f`. -/
theorem isOrderIsomorphic_flattenTuple {k : ℕ} {α : Type*} [LinearOrder α] (f : Fin k → α)
    (hf : Function.Injective f) : IsOrderIsomorphic (flattenTuple f hf).perm f := by
  by_cases hk : 0 < k
  · exact PatternPerm.isOrderIsomorphic_ofTuple hk f hf
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk; subst hk0; intro i; exact Fin.elim0 i

/-- Uniqueness of `flattenTuple`: any order-isomorphic `FinPerm` equals `flattenTuple f hf`. -/
theorem flattenTuple_eq_of_isOrderIsomorphic {k : ℕ} {α : Type*} [LinearOrder α] {f : Fin k → α}
    (hf : Function.Injective f) {π : FinPerm} (hlen : π.len = k)
    (hiso : IsOrderIsomorphic (fun i : Fin k ↦ π.perm (i.cast hlen.symm)) f) :
    π = flattenTuple f hf := by
  cases π with | mk m p =>
    dsimp at hlen; subst hlen
    exact congrArg ofPerm (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      (hiso.trans (isOrderIsomorphic_flattenTuple f hf).symm))

@[simp, grind =] theorem flattenTuple_perm (π : FinPerm) :
    flattenTuple π.perm π.perm.injective = π :=
  (flattenTuple_eq_of_isOrderIsomorphic π.perm.injective rfl (IsOrderIsomorphic.refl π.perm)).symm
@[simp] theorem flattenTuple_zero {α : Type*} [LinearOrder α] (f : Fin 0 → α)
    (hf : Function.Injective f) : flattenTuple f hf = epsilon := by
  simp [eq_epsilon_iff_len_eq_zero]

private lemma orderEmb_eq_cast_enumFinset {k n : ℕ} (e : Fin k ↪o Fin n) :
    e = (Fin.castOrderIso
      (by simp : k = (Finset.univ.map e.toEmbedding).card)).toOrderEmbedding.trans
      (PatternPerm.enumFinset (Finset.univ.map e.toEmbedding)) := by
  let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
  have hS : S.card = k := by simp [S]
  let g : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hg : StrictMono g := fun _ _ hij ↦
    (S.orderIsoOfFin hS).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hij)
  let h : Fin k → Fin k := fun i ↦
    (S.orderIsoOfFin hS).symm ⟨PatternPerm.enumFinset S (i.cast hS.symm),
      PatternPerm.enumFinset_mem S _⟩
  have hh : StrictMono h := fun _ _ hij ↦ (S.orderIsoOfFin hS).symm.strictMono
    (show (⟨PatternPerm.enumFinset S _, _⟩ : S) < ⟨PatternPerm.enumFinset S _, _⟩ from
      (PatternPerm.enumFinset S).strictMono hij)
  exact DFunLike.ext _ _ fun i ↦ congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective
    ((congrFun hg.eq_id i).trans (congrFun hh.eq_id i).symm))

/-- Kernel-computable finset of all strictly increasing maps `Fin k ↪o Fin n`. -/
def orderEmbeddings (k n : ℕ) : Finset (Fin k ↪o Fin n) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach.map
    ⟨fun S ↦ (Fin.castOrderIso (Finset.mem_powersetCard.mp S.2).2.symm).toOrderEmbedding.trans
        (PatternPerm.enumFinset S.1),
     fun S₁ S₂ h ↦ Subtype.ext <| by
       have himg : ∀ (T : Finset (Fin n)) (hT : T.card = k),
           Finset.univ.map ((Fin.castOrderIso hT.symm).toOrderEmbedding.trans
             (PatternPerm.enumFinset T)).toEmbedding = T := fun T hT ↦ by
         ext x; rw [Finset.mem_map]
         change (∃ i : Fin k, i ∈ Finset.univ ∧
           PatternPerm.enumFinset T (i.cast hT.symm) = x) ↔ x ∈ T
         refine ⟨fun ⟨_, _, hx⟩ ↦ hx ▸ PatternPerm.enumFinset_mem T _, fun hx ↦ ?_⟩
         rcases Finset.mem_map.mp ((PatternPerm.map_univ_enumFinset T).symm ▸ hx) with ⟨r, _, rfl⟩
         exact ⟨r.cast hT, Finset.mem_univ _, by simp⟩
       exact (himg S₁.1 (Finset.mem_powersetCard.mp S₁.2).2).symm.trans
         ((congrArg (fun d : Fin k ↪o Fin n ↦ Finset.univ.map d.toEmbedding) h).trans
           (himg S₂.1 (Finset.mem_powersetCard.mp S₂.2).2))⟩

@[simp] theorem mem_orderEmbeddings {k n : ℕ} (e : Fin k ↪o Fin n) : e ∈ orderEmbeddings k n := by
  let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
  have hmem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [S]⟩
  refine Finset.mem_map.mpr ⟨⟨S, hmem⟩, Finset.mem_attach _ _, DFunLike.ext _ _ fun i ↦ ?_⟩
  have he := congrArg (fun d : Fin k ↪o Fin n ↦ d i) (orderEmb_eq_cast_enumFinset e)
  exact (congrArg (PatternPerm.enumFinset S) (Fin.ext rfl)).trans he.symm

@[simp, grind =] theorem card_orderEmbeddings (k n : ℕ) :
    (orderEmbeddings k n).card = n.choose k := by simp [orderEmbeddings, Finset.card_powersetCard]

/-- The identity order-embedding on `Fin n`. -/
def FinPerm.reflEmb (n : ℕ) : Fin n ↪o Fin n := (OrderIso.refl (Fin n)).toOrderEmbedding
@[simp, grind =] theorem FinPerm.reflEmb_apply {n : ℕ} (i : Fin n) : FinPerm.reflEmb n i = i := rfl

/-- The subpermutation of `π` induced by `e : Fin k ↪o Fin π.len`, flattening `i ↦ π.perm (e i)`. -/
def FinPerm.subpermAt (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) : FinPerm :=
  flattenTuple (fun i ↦ π.perm (e i)) (π.perm.injective.comp e.injective)
@[simp, grind =] theorem len_subpermAt (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    (π.subpermAt e).len = k := rfl

/-- `π.subpermAt e` is order-isomorphic to `i ↦ π.perm (e i)`. -/
theorem isOrderIsomorphic_subpermAt (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    IsOrderIsomorphic (π.subpermAt e).perm (fun i ↦ π.perm (e i)) :=
  isOrderIsomorphic_flattenTuple _ _

private lemma perm_val_eq_of_eq {σ τ : FinPerm} (h : σ = τ) (r : Fin σ.len) :
    (σ.perm r).val = (τ.perm (r.cast (congrArg FinPerm.len h))).val := by subst h; rfl

/-- If `π.subpermAt e = p`, then `i ↦ π.perm (e i)` is order-isomorphic to `p.perm`. -/
theorem isOrderIsomorphic_of_subpermAt_eq {π p : FinPerm} (e : Fin p.len ↪o Fin π.len)
    (h : π.subpermAt e = p) : IsOrderIsomorphic (fun i ↦ π.perm (e i)) p.perm := fun i j ↦ by
  have hi : ((π.subpermAt e).perm i).val = (p.perm i).val := perm_val_eq_of_eq h i
  have hj : ((π.subpermAt e).perm j).val = (p.perm j).val := perm_val_eq_of_eq h j
  refine (isOrderIsomorphic_subpermAt π e i j).symm.trans ?_
  change ((π.subpermAt e).perm i).val < ((π.subpermAt e).perm j).val ↔
    (p.perm i).val < (p.perm j).val
  rw [hi, hj]

@[simp, grind =] theorem subpermAt_refl (π : FinPerm) :
    π.subpermAt (FinPerm.reflEmb π.len) = π := flattenTuple_perm π
@[simp, grind =] theorem subpermAt_trans (π : FinPerm) {j k : ℕ} (d : Fin j ↪o Fin k)
    (e : Fin k ↪o Fin π.len) : (π.subpermAt e).subpermAt d = π.subpermAt (d.trans e) :=
  flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp (d.trans e).injective) rfl
    fun r₁ r₂ ↦ (isOrderIsomorphic_subpermAt (π.subpermAt e) d r₁ r₂).trans
      (isOrderIsomorphic_subpermAt π e (d r₁) (d r₂))

/-- Transitivity of `subpermAt` equality along composed embeddings `e.trans f`. -/
theorem subpermAt_trans_of_eq {π p q : FinPerm} (e : Fin q.len ↪o Fin p.len)
    (f : Fin p.len ↪o Fin π.len) (hf : π.subpermAt f = p) (he : p.subpermAt e = q) :
    π.subpermAt (e.trans f) = q :=
  (flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp (e.trans f).injective) rfl
    fun r₁ r₂ ↦ ((isOrderIsomorphic_of_subpermAt_eq e he r₁ r₂).symm).trans
      ((isOrderIsomorphic_of_subpermAt_eq f hf (e r₁) (e r₂)).symm)).symm

/-- The subpermutation of `π` induced on a subset `S : Finset (Fin π.len)` of positions. -/
def FinPerm.subpermFinset (π : FinPerm) (S : Finset (Fin π.len)) : FinPerm :=
  π.subpermAt (PatternPerm.enumFinset S)
@[simp, grind =] theorem len_subpermFinset (π : FinPerm) (S : Finset (Fin π.len)) :
    (π.subpermFinset S).len = S.card := rfl

/-- Position subsets of `π` of cardinality at most `m`. -/
def subwordFinsetsLe (m : ℕ) (π : FinPerm) : Finset (Finset (Fin π.len)) :=
  (Finset.univ : Finset (Fin π.len)).powerset.filter (fun S ↦ S.card ≤ m)
@[simp, grind =] theorem mem_subwordFinsetsLe {m : ℕ} {π : FinPerm} {S : Finset (Fin π.len)} :
    S ∈ subwordFinsetsLe m π ↔ S.card ≤ m := by simp [subwordFinsetsLe]

/-- Dependent index embeddings `(k, e)` (`e : Fin k ↪o Fin π.len`) into `π` of length `k ≤ m`. -/
def subwordIndicesLe (m : ℕ) (π : FinPerm) : Finset (Σ k : ℕ, Fin k ↪o Fin π.len) :=
  (Finset.range (m + 1)).disjiUnion
    (fun k ↦ (orderEmbeddings k π.len).map ⟨fun e ↦ ⟨k, e⟩,
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩)
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp h₂ with ⟨_, _, hEq⟩
      exact hne (Sigma.mk.inj hEq).1.symm

@[simp, grind =] theorem mem_subwordIndicesLe {m : ℕ} {π : FinPerm}
    {x : Σ k : ℕ, Fin k ↪o Fin π.len} : x ∈ subwordIndicesLe m π ↔ x.1 ≤ m := by
  rcases x with ⟨k, e⟩; refine Finset.mem_disjiUnion.trans ?_
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_map, mem_orderEmbeddings, true_and]
  exact ⟨fun ⟨a, ha, _, h⟩ ↦ (Sigma.mk.inj h).1 ▸ ha, fun hk ↦ ⟨k, hk, e, rfl⟩⟩

/-- Classical pattern containment on `FinPerm` (including `epsilon`). -/
def ContainsClassical (π p : FinPerm) : Prop := ∃ e : Fin p.len ↪o Fin π.len, π.subpermAt e = p
/-- Classical pattern avoidance on `FinPerm`. -/
def AvoidsClassical (π p : FinPerm) : Prop := ¬ ContainsClassical π p
theorem containsClassical_def (π p : FinPerm) :
    ContainsClassical π p ↔ ∃ e : Fin p.len ↪o Fin π.len, π.subpermAt e = p := Iff.rfl
theorem avoidsClassical_def (π p : FinPerm) :
    AvoidsClassical π p ↔ ¬ ContainsClassical π p := Iff.rfl
@[simp, grind =] theorem avoidsClassical_iff {π p : FinPerm} :
    AvoidsClassical π p ↔ ¬ ContainsClassical π p := Iff.rfl

instance instDecidableRelContainsClassical : DecidableRel ContainsClassical := fun π p ↦
  decidable_of_iff (∃ e ∈ orderEmbeddings p.len π.len, π.subpermAt e = p)
    ⟨fun ⟨e, _, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, mem_orderEmbeddings e, he⟩⟩
instance instDecidableRelAvoidsClassical : DecidableRel AvoidsClassical := fun π p ↦
  inferInstanceAs (Decidable (¬ ContainsClassical π p))

@[refl] theorem ContainsClassical.refl (π : FinPerm) : ContainsClassical π π :=
  ⟨FinPerm.reflEmb π.len, subpermAt_refl π⟩
/-- Transitivity of classical pattern containment on `FinPerm`. -/
theorem ContainsClassical.trans {π q p : FinPerm} (hπq : ContainsClassical π q)
    (hqp : ContainsClassical q p) : ContainsClassical π p := by
  rcases hπq with ⟨f, hf⟩; rcases hqp with ⟨e, he⟩
  exact ⟨e.trans f, subpermAt_trans_of_eq e f hf he⟩
/-- Length monotonicity of classical pattern containment. -/
theorem ContainsClassical.len_le {π p : FinPerm} (h : ContainsClassical π p) : p.len ≤ π.len := by
  rcases h with ⟨e, _⟩; simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

/-- Antisymmetry of classical pattern containment on `FinPerm`. -/
theorem ContainsClassical.antisymm {π p : FinPerm} (h₁ : ContainsClassical π p)
    (h₂ : ContainsClassical p π) : π = p := by
  rcases h₁ with ⟨e, he⟩
  have hlen := le_antisymm (ContainsClassical.len_le ⟨e, he⟩) (ContainsClassical.len_le h₂)
  cases π with | mk n q => cases p with | mk m r =>
    dsimp at hlen e he; subst hlen
    have he' : e = FinPerm.reflEmb m := DFunLike.ext _ _ (congrFun e.strictMono.eq_id)
    rwa [he', subpermAt_refl] at he

@[simp] theorem containsClassical_epsilon (π : FinPerm) : ContainsClassical π epsilon :=
  ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun {a} ↦ Fin.elim0 a⟩, by simp [eq_epsilon_iff_len_eq_zero]⟩
@[simp] theorem containsClassical_of_epsilon {p : FinPerm} :
    ContainsClassical epsilon p ↔ p = epsilon :=
  ⟨fun h ↦ eq_epsilon_iff_len_eq_zero.mpr (Nat.eq_zero_of_le_zero (ContainsClassical.len_le h)),
   fun h ↦ h ▸ ContainsClassical.refl epsilon⟩

/-- Bridge between `ContainsClassical` and `Equiv.Perm.ContainsPattern` for `0 < p.len`. -/
theorem containsClassical_iff_containsPattern (π : FinPerm) {p : FinPerm} (hp : 0 < p.len) :
    ContainsClassical π p ↔ π.perm.ContainsPattern (p.toPatternPerm hp) := by
  rw [Equiv.Perm.containsPattern_iff_exists_ofTuple_eq]; refine exists_congr fun e ↦ ?_
  change flattenTuple _ _ = p ↔ PatternPerm.ofTuple hp _ _ = p.toPatternPerm hp
  rw [flattenTuple_eq_ofPatternPerm_ofTuple hp]
  exact ⟨fun h ↦ ofPatternPerm_injective (h.trans (ofPatternPerm_toPatternPerm p hp).symm),
    fun h ↦ (congrArg ofPatternPerm h).trans (ofPatternPerm_toPatternPerm p hp)⟩

/-- Bridge between `ContainsClassical` and `PatternPerm` `≤` on nonempty permutations. -/
theorem containsClassical_iff_patternPerm_le {π p : FinPerm} (hπ : 0 < π.len) (hp : 0 < p.len) :
    ContainsClassical π p ↔ p.toPatternPerm hp ≤ π.toPatternPerm hπ :=
  (containsClassical_iff_containsPattern π hp).trans
    (Equiv.Perm.containsPattern_iff_le_ofPerm hπ π.perm (p.toPatternPerm hp))
@[simp] theorem containsClassical_ofPatternPerm_iff (π p : PatternPerm) :
    ContainsClassical (ofPatternPerm π) (ofPatternPerm p) ↔ p ≤ π :=
  containsClassical_iff_patternPerm_le π.size_pos p.size_pos

/-! ### 2. Mesh Patterns, Grid Boxes, Maximal Shadings, and Avoidance (`MeshPattern`) -/

/-- A Brändén–Claesson mesh pattern `(p, R)` on `patt` with shading in
`{0, ..., patt.len} × {0, ..., patt.len}`. -/
@[ext]
structure MeshPattern where
  /-- The underlying classical pattern. -/
  patt : FinPerm
  /-- The shaded grid boxes in `{0, ..., patt.len} × {0, ..., patt.len}`. -/
  shading : Finset (Fin (patt.len + 1) × Fin (patt.len + 1))

/-- Extensionality for `MeshPattern` along equality of underlying classical patterns. -/
theorem MeshPattern.eq_of_patt_eq {m₁ m₂ : MeshPattern} (hp : m₁.patt = m₂.patt)
    (hsh : ∀ a b : Fin (m₁.patt.len + 1),
      ((a, b) ∈ m₁.shading ↔
        (a.cast (by rw [hp]), b.cast (by rw [hp])) ∈ m₂.shading)) : m₁ = m₂ := by
  cases m₁; cases m₂; dsimp at hp hsh; subst hp; congr 1; ext ⟨a, b⟩; exact hsh a b

instance instDecidableEqMeshPattern : DecidableEq MeshPattern := fun m₁ m₂ ↦
  if hp : m₁.patt = m₂.patt then
    decidable_of_iff
      ((List.finRange (m₁.patt.len + 1)).all fun a ↦
        (List.finRange (m₁.patt.len + 1)).all fun b ↦
          decide ((a, b) ∈ m₁.shading) ==
            decide ((a.cast (by rw [hp]), b.cast (by rw [hp])) ∈ m₂.shading))
      ⟨fun h ↦ MeshPattern.eq_of_patt_eq hp fun a b ↦ by
         have ha := List.all_eq_true.mp h a (List.mem_finRange a)
         simpa using List.all_eq_true.mp ha b (List.mem_finRange b),
       fun h ↦ by subst h; simp⟩
  else isFalse (fun h ↦ hp (congrArg MeshPattern.patt h))

/-- Construct a `MeshPattern` from a classical pattern `p` and a list of `(a, b)` coordinates. -/
def mkMesh (p : FinPerm) (boxes : List (ℕ × ℕ)) : MeshPattern where
  patt := p
  shading := (boxes.filterMap fun ab ↦
    if h : ab.1 < p.len + 1 ∧ ab.2 < p.len + 1 then some (⟨ab.1, h.1⟩, ⟨ab.2, h.2⟩)
    else none).toFinset

@[simp, grind =] theorem patt_mkMesh (p : FinPerm) (boxes : List (ℕ × ℕ)) :
    (mkMesh p boxes).patt = p := rfl
@[simp, grind =] theorem mem_shading_mkMesh {p : FinPerm} {boxes : List (ℕ × ℕ)}
    {box : Fin (p.len + 1) × Fin (p.len + 1)} :
    box ∈ (mkMesh p boxes).shading ↔ (box.1.val, box.2.val) ∈ boxes := by
  change box ∈ (boxes.filterMap fun ab ↦
    if h : ab.1 < p.len + 1 ∧ ab.2 < p.len + 1 then some (⟨ab.1, h.1⟩, ⟨ab.2, h.2⟩)
    else none).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨ab, hab, hEq⟩ ↦ ?_, fun hmem ↦ ⟨(box.1.val, box.2.val), hmem, ?_⟩⟩
  · split_ifs at hEq; cases hEq; exact hab
  · split_ifs with h; · rfl
    · exact absurd ⟨box.1.isLt, box.2.isLt⟩ h

/-- The classical mesh pattern `(p, ∅)` with empty shading. -/
def classicalMesh (p : FinPerm) : MeshPattern := ⟨p, ∅⟩
/-- The fully shaded mesh pattern `(p, {0, ..., k} × {0, ..., k})`. -/
def fullMesh (p : FinPerm) : MeshPattern := ⟨p, Finset.univ⟩
/-- Predicate identifying classical (unshaded) mesh patterns `(p, ∅)`. -/
def IsClassicalMesh (mp : MeshPattern) : Prop := mp.shading = ∅
/-- Predicate identifying fully shaded mesh patterns `(p, {0, ..., k} × {0, ..., k})`. -/
def IsFullyShadedMesh (mp : MeshPattern) : Prop := mp.shading = Finset.univ

@[simp, grind =] theorem patt_classicalMesh (p : FinPerm) : (classicalMesh p).patt = p := rfl
@[simp, grind =] theorem shading_classicalMesh (p : FinPerm) : (classicalMesh p).shading = ∅ := rfl
@[simp, grind =] theorem patt_fullMesh (p : FinPerm) : (fullMesh p).patt = p := rfl
@[simp, grind =] theorem shading_fullMesh (p : FinPerm) : (fullMesh p).shading = Finset.univ := rfl

instance instDecidablePredIsClassicalMesh : DecidablePred IsClassicalMesh := fun mp ↦
  inferInstanceAs (Decidable (mp.shading = ∅))
instance instDecidablePredIsFullyShadedMesh : DecidablePred IsFullyShadedMesh := fun mp ↦
  inferInstanceAs (Decidable (mp.shading = Finset.univ))

@[simp] theorem isClassicalMesh_iff_eq_classicalMesh {mp : MeshPattern} :
    IsClassicalMesh mp ↔ mp = classicalMesh mp.patt := by
  cases mp; simp [IsClassicalMesh, classicalMesh]
@[simp] theorem isFullyShadedMesh_iff_eq_fullMesh {mp : MeshPattern} :
    IsFullyShadedMesh mp ↔ mp = fullMesh mp.patt := by
  cases mp; simp [IsFullyShadedMesh, fullMesh]

private lemma card_filter_val_lt {k a : ℕ} (ha : a ≤ k) :
    (Finset.univ.filter (fun r : Fin k ↦ r.val < a)).card = a := by
  have heq : Finset.univ.filter (fun r : Fin k ↦ r.val < a) =
      (Finset.univ : Finset (Fin a)).map ⟨fun j ↦ ⟨j.val, j.isLt.trans_le ha⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma strictMono_lt_iff_val_lt_card {k : ℕ} {β : Type*} [LinearOrder β]
    {g : Fin k → β} (hg : StrictMono g) (y : β) (r : Fin k) :
    g r < y ↔ r.val < (Finset.univ.filter (fun s : Fin k ↦ g s < y)).card := by
  let S := Finset.univ.filter (fun s : Fin k ↦ g s < y)
  have ha : S.card ≤ k := (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  let T := Finset.univ.filter (fun s : Fin k ↦ s.val < S.card)
  have hTcard : T.card = S.card := card_filter_val_lt ha
  have hST : S ⊆ T := fun s hs ↦ by
    by_contra hnot
    have hsa : S.card ≤ s.val := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    have hsub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hg (show t < s from Nat.lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hsa)).trans
          (Finset.mem_filter.mp hs).2⟩, fun hEq ↦ hnot (hEq ▸ hs)⟩
    exact absurd (Finset.card_lt_card hsub) (by omega)
  simpa [S, T] using Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hST (by omega)) r

private lemma card_filter_lt_eq_iff_of_strictMono {k : ℕ} {β : Type*} [LinearOrder β]
    {g : Fin k → β} (hg : StrictMono g) {y : β} (hy : ∀ r : Fin k, g r ≠ y) (a : Fin (k + 1)) :
    (Finset.univ.filter (fun r : Fin k ↦ g r < y)).card = a.val ↔
      (∀ r : Fin k, r.val < a.val → g r < y) ∧ (∀ r : Fin k, a.val ≤ r.val → y < g r) := by
  refine ⟨fun hcard ↦ ⟨fun r hr ↦ (strictMono_lt_iff_val_lt_card hg y r).mpr (hcard ▸ hr),
    fun r hr ↦ ?_⟩, fun ⟨hlt, hgt⟩ ↦ ?_⟩
  · have hnot : ¬ g r < y := by rw [strictMono_lt_iff_val_lt_card hg y r, hcard]; omega
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hy r).symm
  · have hEq : Finset.univ.filter (fun r : Fin k ↦ g r < y) =
        Finset.univ.filter (fun r : Fin k ↦ r.val < a.val) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by by_contra hge; exact lt_asymm h (hgt r (Nat.le_of_not_lt hge)), hlt r⟩
    rw [hEq, card_filter_val_lt (Nat.le_of_lt_succ a.isLt)]

/-- The grid box `(a, b) ∈ Fin (k + 1) × Fin (k + 1)` into which position `i` of `π` falls
relative to the subword at `e : Fin k ↪o Fin π.len`. -/
def gridBox (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) (i : Fin π.len) :
    Fin (k + 1) × Fin (k + 1) :=
  (⟨(Finset.univ.filter (fun r : Fin k ↦ e r < i)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩,
   ⟨(Finset.univ.filter (fun r : Fin k ↦ π.perm (e r) < π.perm i)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩)

@[simp, grind =] theorem gridBox_fst_val (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len)
    (i : Fin π.len) :
    (gridBox π e i).1.val = (Finset.univ.filter (fun r : Fin k ↦ e r < i)).card := rfl
@[simp, grind =] theorem gridBox_snd_val (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len)
    (i : Fin π.len) :
    (gridBox π e i).2.val =
      (Finset.univ.filter (fun r : Fin k ↦ π.perm (e r) < π.perm i)).card := rfl

/-- Horizontal boundary characterization of `gridBox` for `i` outside the range of `e`. -/
theorem gridBox_fst_eq_iff {π : FinPerm} {k : ℕ} {e : Fin k ↪o Fin π.len} {i : Fin π.len}
    (hi : ∀ r : Fin k, e r ≠ i) (a : Fin (k + 1)) :
    (gridBox π e i).1 = a ↔
      (∀ r : Fin k, r.val < a.val → e r < i) ∧ (∀ r : Fin k, a.val ≤ r.val → i < e r) :=
  Fin.ext_iff.trans (card_filter_lt_eq_iff_of_strictMono e.strictMono hi a)

private lemma strictMono_perm_comp_symm {π p : FinPerm} (e : Fin p.len ↪o Fin π.len)
    (hsub : π.subpermAt e = p) :
    StrictMono (fun r : Fin p.len ↦ π.perm (e (p.perm.symm r))) := fun r₁ r₂ hr ↦
  (isOrderIsomorphic_of_subpermAt_eq e hsub (p.perm.symm r₁) (p.perm.symm r₂)).mpr
    (by simpa using hr)

private lemma card_filter_perm_eq_sorted {π p : FinPerm} (e : Fin p.len ↪o Fin π.len)
    (y : Fin π.len) :
    (Finset.univ.filter (fun s : Fin p.len ↦ π.perm (e s) < y)).card =
      (Finset.univ.filter (fun r : Fin p.len ↦ π.perm (e (p.perm.symm r)) < y)).card :=
  Finset.card_bij (fun s _ ↦ p.perm s) (fun _ hs ↦ by simpa using hs)
    (fun _ _ _ _ h ↦ p.perm.injective h)
    (fun r hr ↦ ⟨p.perm.symm r, by simpa using hr, p.perm.apply_symm_apply r⟩)

/-- Vertical boundary characterization of `gridBox` for `i` outside `e` and `p = π.subpermAt e`. -/
theorem gridBox_snd_eq_iff {π p : FinPerm} {e : Fin p.len ↪o Fin π.len}
    (hsub : π.subpermAt e = p) {i : Fin π.len} (hi : ∀ r : Fin p.len, e r ≠ i)
    (b : Fin (p.len + 1)) :
    (gridBox π e i).2 = b ↔
      (∀ r : Fin p.len, r.val < b.val → π.perm (e (p.perm.symm r)) < π.perm i) ∧
      (∀ r : Fin p.len, b.val ≤ r.val → π.perm i < π.perm (e (p.perm.symm r))) := by
  rw [Fin.ext_iff]
  change (Finset.univ.filter (fun s : Fin p.len ↦ π.perm (e s) < π.perm i)).card = b.val ↔ _
  rw [card_filter_perm_eq_sorted (p := p) e (π.perm i)]
  exact card_filter_lt_eq_iff_of_strictMono (strictMono_perm_comp_symm e hsub)
    (fun r hEq ↦ hi (p.perm.symm r) (π.perm.injective hEq)) b

/-- The grid boxes occupied by all non-occurrence elements of `π` relative to `e`. -/
def occupiedBoxes (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    Finset (Fin (k + 1) × Fin (k + 1)) :=
  (Finset.univ.filter (fun i : Fin π.len ↦ i ∉ Finset.univ.map e.toEmbedding)).image (gridBox π e)
@[simp, grind =] theorem mem_occupiedBoxes {π : FinPerm} {k : ℕ} {e : Fin k ↪o Fin π.len}
    {box : Fin (k + 1) × Fin (k + 1)} :
    box ∈ occupiedBoxes π e ↔ ∃ i : Fin π.len, (∀ r : Fin k, e r ≠ i) ∧ gridBox π e i = box := by
  simp [occupiedBoxes]

/-- The maximal shading on `Fin (k + 1) × Fin (k + 1)` compatible with the occurrence `e` in `π`. -/
def maxShading (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ \ occupiedBoxes π e
@[simp, grind =] theorem mem_maxShading {π : FinPerm} {k : ℕ} {e : Fin k ↪o Fin π.len}
    {box : Fin (k + 1) × Fin (k + 1)} :
    box ∈ maxShading π e ↔ ∀ i : Fin π.len, (∀ r : Fin k, e r ≠ i) → gridBox π e i ≠ box := by
  simp only [maxShading, Finset.mem_sdiff, Finset.mem_univ, mem_occupiedBoxes, true_and]
  push Not; rfl

@[simp] theorem occupiedBoxes_refl (p : FinPerm) :
    occupiedBoxes p (FinPerm.reflEmb p.len) = ∅ := by ext; simp
@[simp] theorem maxShading_refl (p : FinPerm) :
    maxShading p (FinPerm.reflEmb p.len) = Finset.univ := by simp [maxShading]

/-- `e` is an occurrence of `mp` in `π` when `π.subpermAt e = mp.patt` and no element outside `e`
lands in `mp.shading`. -/
def IsMeshOccurrence (π : FinPerm) (mp : MeshPattern) (e : Fin mp.patt.len ↪o Fin π.len) : Prop :=
  π.subpermAt e = mp.patt ∧
    ∀ i : Fin π.len, (∀ r : Fin mp.patt.len, e r ≠ i) → gridBox π e i ∉ mp.shading
theorem isMeshOccurrence_def (π : FinPerm) (mp : MeshPattern)
    (e : Fin mp.patt.len ↪o Fin π.len) :
    IsMeshOccurrence π mp e ↔
      π.subpermAt e = mp.patt ∧
        ∀ i : Fin π.len, (∀ r : Fin mp.patt.len, e r ≠ i) → gridBox π e i ∉ mp.shading := Iff.rfl
instance instDecidableIsMeshOccurrence (π : FinPerm) (mp : MeshPattern)
    (e : Fin mp.patt.len ↪o Fin π.len) : Decidable (IsMeshOccurrence π mp e) :=
  inferInstanceAs (Decidable (_ ∧ _))

@[simp] theorem isMeshOccurrence_iff_subset_maxShading {π : FinPerm} {mp : MeshPattern}
    {e : Fin mp.patt.len ↪o Fin π.len} :
    IsMeshOccurrence π mp e ↔ π.subpermAt e = mp.patt ∧ mp.shading ⊆ maxShading π e :=
  and_congr_right fun _ ↦ by
    simp only [Finset.subset_iff, mem_maxShading]
    exact ⟨fun h b hb i hi hEq ↦ h i hi (hEq ▸ hb), fun h i hi hb ↦ h hb i hi rfl⟩

/-- Containment of a mesh pattern `mp` in a finite permutation `π`. -/
def ContainsMesh (π : FinPerm) (mp : MeshPattern) : Prop :=
  ∃ e : Fin mp.patt.len ↪o Fin π.len, IsMeshOccurrence π mp e
/-- Avoidance of a mesh pattern `mp` by a finite permutation `π`. -/
def AvoidsMesh (π : FinPerm) (mp : MeshPattern) : Prop := ¬ ContainsMesh π mp
theorem containsMesh_def (π : FinPerm) (mp : MeshPattern) :
    ContainsMesh π mp ↔ ∃ e : Fin mp.patt.len ↪o Fin π.len, IsMeshOccurrence π mp e := Iff.rfl
theorem avoidsMesh_def (π : FinPerm) (mp : MeshPattern) :
    AvoidsMesh π mp ↔ ¬ ContainsMesh π mp := Iff.rfl
@[simp, grind =] theorem avoidsMesh_iff {π : FinPerm} {mp : MeshPattern} :
    AvoidsMesh π mp ↔ ¬ ContainsMesh π mp := Iff.rfl

instance instDecidableRelContainsMesh : DecidableRel ContainsMesh := fun π mp ↦
  decidable_of_iff (∃ e ∈ orderEmbeddings mp.patt.len π.len, IsMeshOccurrence π mp e)
    ⟨fun ⟨e, _, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, mem_orderEmbeddings e, he⟩⟩
instance instDecidableRelAvoidsMesh : DecidableRel AvoidsMesh := fun π mp ↦
  inferInstanceAs (Decidable (¬ ContainsMesh π mp))

/-- Every subword embedding `e` into `π` occurs with its maximal shading `maxShading π e`. -/
theorem isMeshOccurrence_maxShading (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    IsMeshOccurrence π ⟨π.subpermAt e, maxShading π e⟩ e :=
  isMeshOccurrence_iff_subset_maxShading.mpr ⟨rfl, Finset.Subset.refl _⟩
/-- `π` contains `(π.subpermAt e, maxShading π e)` for every embedding `e`. -/
theorem containsMesh_maxShading (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    ContainsMesh π ⟨π.subpermAt e, maxShading π e⟩ := ⟨e, isMeshOccurrence_maxShading π e⟩

/-- Every occurrence of `mp` in `π` extends to `(mp.patt, maxShading π e)`. -/
theorem exists_maxShading_superset_of_containsMesh {π : FinPerm} {mp : MeshPattern}
    (h : ContainsMesh π mp) :
    ∃ e : Fin mp.patt.len ↪o Fin π.len,
      π.subpermAt e = mp.patt ∧ mp.shading ⊆ maxShading π e ∧
        ContainsMesh π ⟨mp.patt, maxShading π e⟩ := by
  rcases h with ⟨e, he⟩; rcases isMeshOccurrence_iff_subset_maxShading.mp he with ⟨hsub, hR⟩
  exact ⟨e, hsub, hR, ⟨e, isMeshOccurrence_iff_subset_maxShading.mpr ⟨hsub, Finset.Subset.refl _⟩⟩⟩

/-- Length bound from mesh containment: `mp.patt.len ≤ π.len`. -/
theorem ContainsMesh.len_le {π : FinPerm} {mp : MeshPattern} (h : ContainsMesh π mp) :
    mp.patt.len ≤ π.len := by
  rcases h with ⟨e, _⟩; simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

@[simp] theorem containsMesh_classicalMesh_iff {π p : FinPerm} :
    ContainsMesh π (classicalMesh p) ↔ ContainsClassical π p := by
  dsimp only [ContainsMesh, IsMeshOccurrence, classicalMesh, ContainsClassical]
  refine exists_congr fun _ ↦ ?_; simp only [Finset.notMem_empty, not_false_eq_true, implies_true,
    and_true]

/-- Antitonicity of mesh containment in the shading (`R₁ ⊆ R₂`). -/
theorem ContainsMesh.mono_shading {π p : FinPerm}
    {R₁ R₂ : Finset (Fin (p.len + 1) × Fin (p.len + 1))} (hR : R₁ ⊆ R₂)
    (h : ContainsMesh π ⟨p, R₂⟩) : ContainsMesh π ⟨p, R₁⟩ := by
  rcases h with ⟨e, he⟩; rw [isMeshOccurrence_iff_subset_maxShading] at he
  exact ⟨e, isMeshOccurrence_iff_subset_maxShading.mpr ⟨he.1, hR.trans he.2⟩⟩

@[simp] theorem containsMesh_self (mp : MeshPattern) : ContainsMesh mp.patt mp :=
  ⟨FinPerm.reflEmb mp.patt.len, isMeshOccurrence_iff_subset_maxShading.mpr
    ⟨subpermAt_refl mp.patt, by rw [maxShading_refl]; exact Finset.subset_univ _⟩⟩

@[simp] theorem containsMesh_fullMesh_iff {π p : FinPerm} :
    ContainsMesh π (fullMesh p) ↔ π = p := by
  refine ⟨fun ⟨e, hsub, hbox⟩ ↦ ?_, fun h ↦ h ▸ containsMesh_self (fullMesh p)⟩
  have hsurj : Function.Surjective e := fun i ↦ by
    by_contra hi; push Not at hi; exact hbox i hi (Finset.mem_univ _)
  have hlen : p.len = π.len := by
    have hbij := Fintype.card_of_bijective (f := e) ⟨e.injective, hsurj⟩
    rwa [Fintype.card_fin, Fintype.card_fin] at hbij
  cases π with | mk n q => cases p with | mk m r =>
    dsimp at hlen e hsub; subst hlen
    have hid : e = FinPerm.reflEmb m := DFunLike.ext _ _ (congrFun e.strictMono.eq_id)
    rwa [hid, subpermAt_refl] at hsub

/-- The set `Av(P)` of all finite permutations avoiding every mesh pattern in `P`. -/
def avoidsSet (P : Set MeshPattern) : Set FinPerm := {π | ∀ mp ∈ P, AvoidsMesh π mp}
/-- The bounded avoidance set `Av(P)_{≤ n}` of permutations of length at most `n` avoiding `P`. -/
def avoidsLe (P : Set MeshPattern) (n : ℕ) : Set FinPerm := {π ∈ avoidsSet P | π.len ≤ n}
/-- Computable finset `Av(P)_{≤ n}` for a finite pattern set `P : Finset MeshPattern`. -/
def avoidsFinsetLe (P : Finset MeshPattern) (n : ℕ) : Finset FinPerm :=
  (permsLe n).filter (fun π ↦ ∀ mp ∈ P, AvoidsMesh π mp)

theorem avoidsSet_def (P : Set MeshPattern) :
    avoidsSet P = {π | ∀ mp ∈ P, AvoidsMesh π mp} := rfl
@[simp, grind =] theorem mem_avoidsSet {P : Set MeshPattern} {π : FinPerm} :
    π ∈ avoidsSet P ↔ ∀ mp ∈ P, AvoidsMesh π mp := Iff.rfl
@[simp, grind =] theorem mem_avoidsLe {P : Set MeshPattern} {n : ℕ} {π : FinPerm} :
    π ∈ avoidsLe P n ↔ π ∈ avoidsSet P ∧ π.len ≤ n := Iff.rfl
@[simp, grind =] theorem mem_avoidsFinsetLe {P : Finset MeshPattern} {n : ℕ} {π : FinPerm} :
    π ∈ avoidsFinsetLe P n ↔ π ∈ avoidsLe (P : Set MeshPattern) n := by
  simp [avoidsFinsetLe, avoidsLe, avoidsSet, and_comm]
/-- Antitonicity of `avoidsSet` in the forbidden pattern set. -/
theorem avoidsSet_antitone {P Q : Set MeshPattern} (h : P ⊆ Q) : avoidsSet Q ⊆ avoidsSet P :=
  fun _ hπ mp hmp ↦ hπ mp (h hmp)

/-- `P` is a mesh-pattern basis for `A` when `A = avoidsSet P` and no proper subset defines `A`. -/
def IsMeshBasis (P : Set MeshPattern) (A : Set FinPerm) : Prop :=
  A = avoidsSet P ∧ ∀ P' ⊂ P, A ≠ avoidsSet P'
/-- `A` is a permutation class when `A = avoidsSet P` for a set `P` of classical mesh patterns. -/
def IsPermutationClass (A : Set FinPerm) : Prop :=
  ∃ P : Set MeshPattern, (∀ mp ∈ P, IsClassicalMesh mp) ∧ A = avoidsSet P

/-- `A` is a permutation class if and only if `A` is downward closed under `ContainsClassical`. -/
theorem isPermutationClass_iff_hereditary {A : Set FinPerm} :
    IsPermutationClass A ↔ ∀ ⦃π q : FinPerm⦄, π ∈ A → ContainsClassical π q → q ∈ A := by
  constructor
  · rintro ⟨P, hcl, rfl⟩ π q hπ hπq mp hmp hqmp
    rw [isClassicalMesh_iff_eq_classicalMesh.mp (hcl mp hmp), containsMesh_classicalMesh_iff]
      at hqmp
    exact hπ mp hmp ((isClassicalMesh_iff_eq_classicalMesh.mp (hcl mp hmp)).symm ▸
      containsMesh_classicalMesh_iff.mpr (hπq.trans hqmp))
  · intro hhered; refine ⟨classicalMesh '' Aᶜ, ?_, ?_⟩
    · rintro _ ⟨_, _, rfl⟩; rfl
    · ext π; simp only [mem_avoidsSet, avoidsMesh_iff]
      refine ⟨fun hπ mp ⟨p, hp, hEq⟩ hc ↦ hp (hhered hπ (containsMesh_classicalMesh_iff.mp
        (hEq ▸ hc))), fun h ↦ ?_⟩
      by_contra hπ; exact h (classicalMesh π) ⟨π, hπ, rfl⟩
        (containsMesh_classicalMesh_iff.mpr (ContainsClassical.refl π))

/-! ### 3. Consequence / Containment of Mesh Patterns (`IsMeshConsequence`) -/

/-- Coarse grid box in `Fin (k + 1) × Fin (k + 1)` refined by a fine box `cd` of `p` along an
embedding `e : Fin k ↪o Fin p.len`. -/
def boxOfRefinement (p : FinPerm) {k : ℕ} (e : Fin k ↪o Fin p.len)
    (cd : Fin (p.len + 1) × Fin (p.len + 1)) : Fin (k + 1) × Fin (k + 1) :=
  (⟨(Finset.univ.filter (fun r : Fin k ↦ (e r).val < cd.1.val)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩,
   ⟨(Finset.univ.filter (fun r : Fin k ↦ (p.perm (e r)).val < cd.2.val)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩)

@[simp] theorem boxOfRefinement_refl (p : FinPerm) (cd : Fin (p.len + 1) × Fin (p.len + 1)) :
    boxOfRefinement p (FinPerm.reflEmb p.len) cd = cd := by
  ext
  · exact card_filter_val_lt (Nat.le_of_lt_succ cd.1.isLt)
  · change (Finset.univ.filter (fun r : Fin p.len ↦ (p.perm r).val < cd.2.val)).card = cd.2.val
    have hbij : (Finset.univ.filter (fun r : Fin p.len ↦ (p.perm r).val < cd.2.val)).card =
        (Finset.univ.filter (fun u : Fin p.len ↦ u.val < cd.2.val)).card :=
      Finset.card_bij (fun r _ ↦ p.perm r) (fun _ hr ↦ by simpa using hr)
        (fun _ _ _ _ h ↦ p.perm.injective h)
        (fun u hu ↦ ⟨p.perm.symm u, by simpa using hu, p.perm.apply_symm_apply u⟩)
    rw [hbij, card_filter_val_lt (Nat.le_of_lt_succ cd.2.isLt)]

/-- Grid-box projection along `e.trans f` factors through `boxOfRefinement p e`. -/
theorem gridBox_trans_eq_boxOfRefinement {π p : FinPerm} {j : ℕ} (e : Fin j ↪o Fin p.len)
    (f : Fin p.len ↪o Fin π.len) (hsub : π.subpermAt f = p) (i : Fin π.len) :
    gridBox π (e.trans f) i = boxOfRefinement p e (gridBox π f i) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only [gridBox, boxOfRefinement] <;>
    congr 1 <;> refine Finset.filter_congr fun r _ ↦ ?_
  · exact strictMono_lt_iff_val_lt_card f.strictMono i (e r)
  · have h1 := strictMono_lt_iff_val_lt_card (strictMono_perm_comp_symm f hsub)
      (π.perm i) (p.perm (e r))
    rwa [Equiv.symm_apply_apply, ← card_filter_perm_eq_sorted (p := p) f (π.perm i)] at h1

/-- Grid-box position of an image point `f s` along `e.trans f` equals `gridBox p e s`. -/
theorem gridBox_trans_apply {π p : FinPerm} {j : ℕ} (e : Fin j ↪o Fin p.len)
    (f : Fin p.len ↪o Fin π.len) (hsub : π.subpermAt f = p) (s : Fin p.len) :
    gridBox π (e.trans f) (f s) = gridBox p e s := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only [gridBox] <;>
    congr 1 <;> refine Finset.filter_congr fun r _ ↦ ?_
  · exact f.lt_iff_lt
  · exact isOrderIsomorphic_of_subpermAt_eq f hsub (e r) s

/-- Functoriality of `boxOfRefinement` along composed embeddings `e₁.trans e₂`. -/
theorem boxOfRefinement_trans {p q : FinPerm} {j : ℕ} (e₁ : Fin j ↪o Fin q.len)
    (e₂ : Fin q.len ↪o Fin p.len) (hsub : p.subpermAt e₂ = q)
    (cd : Fin (p.len + 1) × Fin (p.len + 1)) :
    boxOfRefinement p (e₁.trans e₂) cd = boxOfRefinement q e₁ (boxOfRefinement p e₂ cd) := by
  have hsm₁ : StrictMono (fun s : Fin q.len ↦ (e₂ s).val) := fun _ _ h ↦ e₂.strictMono h
  have hsm₂ : StrictMono (fun u : Fin q.len ↦ (p.perm (e₂ (q.perm.symm u))).val) :=
    fun _ _ h ↦ strictMono_perm_comp_symm e₂ hsub h
  have hbij : (Finset.univ.filter (fun s : Fin q.len ↦ (p.perm (e₂ s)).val < cd.2.val)).card =
      (Finset.univ.filter
        (fun u : Fin q.len ↦ (p.perm (e₂ (q.perm.symm u))).val < cd.2.val)).card :=
    Finset.card_bij (fun s _ ↦ q.perm s) (fun _ hs ↦ by simpa using hs)
      (fun _ _ _ _ h ↦ q.perm.injective h)
      (fun u hu ↦ ⟨q.perm.symm u, by simpa using hu, q.perm.apply_symm_apply u⟩)
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only [boxOfRefinement] <;>
    congr 1 <;> refine Finset.filter_congr fun r _ ↦ ?_
  · exact strictMono_lt_iff_val_lt_card hsm₁ cd.1.val (e₁ r)
  · rw [RelEmbedding.trans_apply, hbij]
    simpa only [Equiv.symm_apply_apply] using
      strictMono_lt_iff_val_lt_card hsm₂ cd.2.val (q.perm (e₁ r))

/-- `mq = (q, R')` is a mesh-pattern consequence of `mp = (p, R)` when `mq` occurs in `p` via some
`e` such that every fine grid box of `p` refining a box in `R'` belongs to `R`. -/
def IsMeshConsequence (mq mp : MeshPattern) : Prop :=
  ∃ e : Fin mq.patt.len ↪o Fin mp.patt.len,
    IsMeshOccurrence mp.patt mq e ∧
      ∀ cd : Fin (mp.patt.len + 1) × Fin (mp.patt.len + 1),
        boxOfRefinement mp.patt e cd ∈ mq.shading → cd ∈ mp.shading

instance instDecidableRelIsMeshConsequence : DecidableRel IsMeshConsequence := fun mq mp ↦
  decidable_of_iff
    (∃ e ∈ orderEmbeddings mq.patt.len mp.patt.len, IsMeshOccurrence mp.patt mq e ∧
      ∀ cd : Fin (mp.patt.len + 1) × Fin (mp.patt.len + 1),
        boxOfRefinement mp.patt e cd ∈ mq.shading → cd ∈ mp.shading)
    ⟨fun ⟨e, _, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, mem_orderEmbeddings e, he⟩⟩

@[refl] theorem IsMeshConsequence.refl (mp : MeshPattern) : IsMeshConsequence mp mp :=
  ⟨FinPerm.reflEmb mp.patt.len, isMeshOccurrence_iff_subset_maxShading.mpr
    ⟨subpermAt_refl mp.patt, by rw [maxShading_refl]; exact Finset.subset_univ _⟩,
    fun cd hcd ↦ by simpa [boxOfRefinement_refl] using hcd⟩
/-- Subset inclusion of shadings on the same classical pattern yields `IsMeshConsequence`. -/
theorem IsMeshConsequence.of_subset_shading {p : FinPerm}
    {R₁ R₂ : Finset (Fin (p.len + 1) × Fin (p.len + 1))} (hR : R₁ ⊆ R₂) :
    IsMeshConsequence ⟨p, R₁⟩ ⟨p, R₂⟩ :=
  ⟨FinPerm.reflEmb p.len, isMeshOccurrence_iff_subset_maxShading.mpr
    ⟨subpermAt_refl p, by rw [maxShading_refl]; exact Finset.subset_univ _⟩,
    fun cd hcd ↦ hR (by simpa [boxOfRefinement_refl] using hcd)⟩
/-- Length bound for mesh-pattern consequence. -/
theorem IsMeshConsequence.len_le {mq mp : MeshPattern} (h : IsMeshConsequence mq mp) :
    mq.patt.len ≤ mp.patt.len := by
  rcases h with ⟨e, _⟩; simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

/-- Soundness of mesh-pattern consequence: if `IsMeshConsequence mq mp` and `π` contains `mp`, then
`π` also contains `mq`. -/
theorem ContainsMesh.of_isMeshConsequence {π : FinPerm} {mq mp : MeshPattern}
    (hcons : IsMeshConsequence mq mp) (hmp : ContainsMesh π mp) : ContainsMesh π mq := by
  rcases hcons with ⟨e, ⟨he_sub, he_occ⟩, href⟩; rcases hmp with ⟨f, hf_sub, hf_occ⟩
  refine ⟨e.trans f, subpermAt_trans_of_eq e f hf_sub he_sub, fun i hi hmem ↦ ?_⟩
  by_cases himg : ∃ s : Fin mp.patt.len, f s = i
  · rcases himg with ⟨s, rfl⟩; rw [gridBox_trans_apply e f hf_sub s] at hmem
    exact he_occ s (fun r hr ↦ hi r (congrArg f hr)) hmem
  · push Not at himg; rw [gridBox_trans_eq_boxOfRefinement e f hf_sub i] at hmem
    exact hf_occ i himg (href (gridBox π f i) hmem)

/-- Avoidance propagates forward along `IsMeshConsequence`. -/
theorem AvoidsMesh.of_isMeshConsequence {π : FinPerm} {mq mp : MeshPattern}
    (hcons : IsMeshConsequence mq mp) (hav : AvoidsMesh π mq) : AvoidsMesh π mp :=
  fun hmp ↦ hav (ContainsMesh.of_isMeshConsequence hcons hmp)

/-- Transitivity of `IsMeshConsequence`. -/
theorem IsMeshConsequence.trans {m₁ m₂ m₃ : MeshPattern} (h₁₂ : IsMeshConsequence m₁ m₂)
    (h₂₃ : IsMeshConsequence m₂ m₃) : IsMeshConsequence m₁ m₃ := by
  rcases h₁₂ with ⟨e₁, ⟨hsub₁, hocc₁⟩, href₁⟩; rcases h₂₃ with ⟨e₂, ⟨hsub₂, hocc₂⟩, href₂⟩
  refine ⟨e₁.trans e₂, ⟨subpermAt_trans_of_eq e₁ e₂ hsub₂ hsub₁, fun i hi hmem ↦ ?_⟩,
    fun cd hcd ↦ ?_⟩
  · by_cases himg : ∃ s : Fin m₂.patt.len, e₂ s = i
    · rcases himg with ⟨s, rfl⟩; rw [gridBox_trans_apply e₁ e₂ hsub₂ s] at hmem
      exact hocc₁ s (fun r hr ↦ hi r (congrArg e₂ hr)) hmem
    · push Not at himg; rw [gridBox_trans_eq_boxOfRefinement e₁ e₂ hsub₂ i] at hmem
      exact hocc₂ i himg (href₁ (gridBox m₃.patt e₂ i) hmem)
  · rw [boxOfRefinement_trans e₁ e₂ hsub₂ cd] at hcd; exact href₂ cd (href₁ _ hcd)

@[simp] theorem isMeshConsequence_classicalMesh_iff {q p : FinPerm} :
    IsMeshConsequence (classicalMesh q) (classicalMesh p) ↔ ContainsClassical p q := by
  dsimp only [IsMeshConsequence, IsMeshOccurrence, classicalMesh, ContainsClassical]
  refine exists_congr fun _ ↦ ?_
  simp only [Finset.notMem_empty, not_false_eq_true, implies_true, imp_self, and_true]


/-! ### 4. Marked Mesh Patterns (`MarkedMeshPattern`) -/

/-- A marked mesh pattern `(p, R, M)` on `patt` with forbidden `shading` and marked regions `marks`,
where each `(reg, req)` requires at least `req` non-occurrence points inside `reg`. -/
structure MarkedMeshPattern where
  /-- The underlying classical pattern. -/
  patt : FinPerm
  /-- Forbidden grid boxes (`0` non-occurrence points allowed). -/
  shading : Finset (Fin (patt.len + 1) × Fin (patt.len + 1))
  /-- Marked regions `(reg, req)` requiring at least `req` non-occurrence points in `reg`. -/
  marks : List (Finset (Fin (patt.len + 1) × Fin (patt.len + 1)) × ℕ)

/-- Build a finset of grid boxes in `Fin (k + 1) × Fin (k + 1)` from coordinate pairs `(a, b)`. -/
def mkBoxFinset (k : ℕ) (boxes : List (ℕ × ℕ)) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  (boxes.filterMap fun ab ↦
    if h : ab.1 < k + 1 ∧ ab.2 < k + 1 then some (⟨ab.1, h.1⟩, ⟨ab.2, h.2⟩) else none).toFinset

@[simp, grind =] theorem mem_mkBoxFinset {k : ℕ} {boxes : List (ℕ × ℕ)}
    {box : Fin (k + 1) × Fin (k + 1)} :
    box ∈ mkBoxFinset k boxes ↔ (box.1.val, box.2.val) ∈ boxes := by
  simp only [mkBoxFinset, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨ab, hab, hEq⟩ ↦ ?_, fun hmem ↦ ⟨(box.1.val, box.2.val), hmem, ?_⟩⟩
  · split_ifs at hEq; cases hEq; exact hab
  · split_ifs with h <;> [rfl; exact absurd ⟨box.1.isLt, box.2.isLt⟩ h]

/-- Construct a `MarkedMeshPattern` from `p`, shaded box coordinates, and marked regions. -/
def mkMarkedMesh (p : FinPerm) (shaded : List (ℕ × ℕ))
    (marked : List (List (ℕ × ℕ) × ℕ)) : MarkedMeshPattern :=
  ⟨p, mkBoxFinset p.len shaded, marked.map fun mr ↦ (mkBoxFinset p.len mr.1, mr.2)⟩

/-- `e` is an occurrence of `mmp` in `π` when `e` is a mesh occurrence of `⟨mmp.patt, mmp.shading⟩`
and each marked region `(reg, req) ∈ mmp.marks` contains at least `req` non-occurrence indices. -/
def IsMarkedMeshOccurrence (π : FinPerm) (mmp : MarkedMeshPattern)
    (e : Fin mmp.patt.len ↪o Fin π.len) : Prop :=
  IsMeshOccurrence π ⟨mmp.patt, mmp.shading⟩ e ∧
    ∀ mr ∈ mmp.marks, mr.2 ≤ (Finset.univ.filter
      (fun i : Fin π.len ↦ (∀ r : Fin mmp.patt.len, e r ≠ i) ∧ gridBox π e i ∈ mr.1)).card

private lemma card_univ_filter_fin_eq_countP {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (List.finRange n).countP (fun i ↦ decide (P i)) := by
  have h : Finset.univ.filter P = ((List.finRange n).filter (fun i ↦ decide (P i))).toFinset := by
    ext i; simp
  rw [h, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.countP_eq_length_filter]

instance instDecidableIsMarkedMeshOccurrence (π : FinPerm) (mmp : MarkedMeshPattern)
    (e : Fin mmp.patt.len ↪o Fin π.len) : Decidable (IsMarkedMeshOccurrence π mmp e) :=
  decidable_of_iff
    (IsMeshOccurrence π ⟨mmp.patt, mmp.shading⟩ e ∧ ∀ mr ∈ mmp.marks,
      mr.2 ≤ (List.finRange π.len).countP
        (fun i ↦ decide ((∀ r : Fin mmp.patt.len, e r ≠ i) ∧ gridBox π e i ∈ mr.1)))
    (and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by rw [card_univ_filter_fin_eq_countP])

/-- Containment of a marked mesh pattern `mmp` in a finite permutation `π`. -/
def ContainsMarkedMesh (π : FinPerm) (mmp : MarkedMeshPattern) : Prop :=
  ∃ e : Fin mmp.patt.len ↪o Fin π.len, IsMarkedMeshOccurrence π mmp e
/-- Avoidance of a marked mesh pattern `mmp` by a finite permutation `π`. -/
def AvoidsMarkedMesh (π : FinPerm) (mmp : MarkedMeshPattern) : Prop :=
  ¬ ContainsMarkedMesh π mmp

theorem isMarkedMeshOccurrence_def (π : FinPerm) (mmp : MarkedMeshPattern)
    (e : Fin mmp.patt.len ↪o Fin π.len) :
    IsMarkedMeshOccurrence π mmp e ↔
      IsMeshOccurrence π ⟨mmp.patt, mmp.shading⟩ e ∧
        ∀ mr ∈ mmp.marks, mr.2 ≤ (Finset.univ.filter
          (fun i : Fin π.len ↦ (∀ r : Fin mmp.patt.len, e r ≠ i) ∧ gridBox π e i ∈ mr.1)).card :=
  Iff.rfl
theorem containsMarkedMesh_def (π : FinPerm) (mmp : MarkedMeshPattern) :
    ContainsMarkedMesh π mmp ↔
      ∃ e : Fin mmp.patt.len ↪o Fin π.len, IsMarkedMeshOccurrence π mmp e := Iff.rfl
theorem avoidsMarkedMesh_def (π : FinPerm) (mmp : MarkedMeshPattern) :
    AvoidsMarkedMesh π mmp ↔ ¬ ContainsMarkedMesh π mmp := Iff.rfl
@[simp, grind =] theorem avoidsMarkedMesh_iff {π : FinPerm} {mmp : MarkedMeshPattern} :
    AvoidsMarkedMesh π mmp ↔ ¬ ContainsMarkedMesh π mmp := Iff.rfl

/-- Prepend `0` and shift an increasing `k`-tuple in `Fin n` into `Fin (n + 1)`. -/
def consZeroIncTuple {k n : ℕ} (t : {l : List (Fin n) // l.length = k ∧ l.Pairwise (· < ·)}) :
    {l : List (Fin (n + 1)) // l.length = k + 1 ∧ l.Pairwise (· < ·)} :=
  ⟨0 :: t.1.map Fin.succ, by simp [t.2.1], List.pairwise_cons.mpr
    ⟨fun y hy ↦ by obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy; exact Fin.succ_pos z,
     t.2.2.map Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h⟩⟩

/-- Shift an increasing `k`-tuple in `Fin n` into `Fin (n + 1)` via `Fin.succ`. -/
def mapSuccIncTuple {k n : ℕ} (t : {l : List (Fin n) // l.length = k ∧ l.Pairwise (· < ·)}) :
    {l : List (Fin (n + 1)) // l.length = k ∧ l.Pairwise (· < ·)} :=
  ⟨t.1.map Fin.succ, by simp [t.2.1], t.2.2.map Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h⟩

/-- List-based enumeration of strictly increasing `k`-tuples in `Fin n` for fast `decide`. -/
def incTuples : (k n : ℕ) → List {l : List (Fin n) // l.length = k ∧ l.Pairwise (· < ·)}
  | 0, _ => [⟨[], rfl, .nil⟩]
  | _ + 1, 0 => []
  | k + 1, n + 1 =>
    (incTuples k n).map consZeroIncTuple ++ (incTuples (k + 1) n).map mapSuccIncTuple

/-- Convert a strictly increasing `k`-tuple in `Fin n` into an order embedding `Fin k ↪o Fin n`. -/
def embOfIncTuple {k n : ℕ} (t : {l : List (Fin n) // l.length = k ∧ l.Pairwise (· < ·)}) :
    Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r : Fin k ↦ t.1[r.val]'(r.isLt.trans_eq t.2.1.symm))
    fun r₁ r₂ hr ↦ List.pairwise_iff_getElem.mp t.2.2 r₁.val r₂.val _ _ hr

private lemma exists_mem_incTuples : ∀ {k n : ℕ} (e : Fin k ↪o Fin n),
    ∃ t ∈ incTuples k n, embOfIncTuple t = e
  | 0, _, e => ⟨⟨[], rfl, .nil⟩, by simp [incTuples], DFunLike.ext _ _ fun r ↦ Fin.elim0 r⟩
  | _ + 1, 0, e => Fin.elim0 (e 0)
  | k + 1, n + 1, e => by
    by_cases he0 : e 0 = 0
    · have hne : ∀ r : Fin k, e r.succ ≠ 0 := fun r ↦
        ne_of_gt (he0 ▸ e.strictMono (Fin.succ_pos r))
      let e' : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (fun r ↦ (e r.succ).pred (hne r))
        fun _ _ hr ↦ Fin.pred_lt_pred_iff.mpr (e.strictMono (Fin.succ_lt_succ_iff.mpr hr))
      obtain ⟨t, hmem, hEq⟩ := exists_mem_incTuples e'
      refine ⟨consZeroIncTuple t, List.mem_append_left _ (List.mem_map.mpr ⟨t, hmem, rfl⟩),
        DFunLike.ext _ _ fun s ↦ Fin.cases he0.symm (fun r ↦ ?_) s⟩
      have hr := DFunLike.congr_fun hEq r
      change (t.1.map Fin.succ)[r.val]'(by simp [t.2.1]) = e r.succ
      rw [List.getElem_map]; exact (congrArg Fin.succ hr).trans (Fin.succ_pred _ (hne r))
    · have hne : ∀ s : Fin (k + 1), e s ≠ 0 := fun s ↦
        ne_of_gt ((Nat.pos_iff_ne_zero.mpr (Fin.val_ne_of_ne he0)).trans_le (e.monotone s.zero_le))
      let e' : Fin (k + 1) ↪o Fin n := OrderEmbedding.ofStrictMono (fun s ↦ (e s).pred (hne s))
        fun _ _ hs ↦ Fin.pred_lt_pred_iff.mpr (e.strictMono hs)
      obtain ⟨t, hmem, hEq⟩ := exists_mem_incTuples e'
      refine ⟨mapSuccIncTuple t, List.mem_append_right _ (List.mem_map.mpr ⟨t, hmem, rfl⟩),
        DFunLike.ext _ _ fun s ↦ ?_⟩
      have hs := DFunLike.congr_fun hEq s
      change (t.1.map Fin.succ)[s.val]'(by simp [t.2.1]; omega) = e s
      rw [List.getElem_map]; exact (congrArg Fin.succ hs).trans (Fin.succ_pred _ (hne s))

instance instDecidableRelContainsMarkedMesh : DecidableRel ContainsMarkedMesh := fun π mmp ↦
  decidable_of_iff
    (∃ t ∈ incTuples mmp.patt.len π.len, IsMarkedMeshOccurrence π mmp (embOfIncTuple t))
    ⟨fun ⟨t, _, ht⟩ ↦ ⟨embOfIncTuple t, ht⟩, fun ⟨e, he⟩ ↦ by
      obtain ⟨t, ht_mem, rfl⟩ := exists_mem_incTuples e; exact ⟨t, ht_mem, he⟩⟩

instance instDecidableRelAvoidsMarkedMesh : DecidableRel AvoidsMarkedMesh := fun π mmp ↦
  inferInstanceAs (Decidable (¬ ContainsMarkedMesh π mmp))

@[simp] theorem containsMarkedMesh_marks_nil_iff (π : FinPerm) (mp : MeshPattern) :
    ContainsMarkedMesh π ⟨mp.patt, mp.shading, []⟩ ↔ ContainsMesh π mp := by
  simp [containsMarkedMesh_def, isMarkedMeshOccurrence_def, containsMesh_def]


end Papers.arxiv_2411_17778

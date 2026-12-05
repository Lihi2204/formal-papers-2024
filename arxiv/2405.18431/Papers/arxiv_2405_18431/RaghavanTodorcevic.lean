module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.CountableIdeal
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2405_18431.LeftSeparation
public import Papers.arxiv_2405_18431.MetricColorings
public import Papers.arxiv_2405_18431.Saturation

import PaperLib.Topology.Metrizable.SierpinskiRat
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Winning Pairs and the Raghavan–Todorčević Construction

This module formalizes winning points and winning pairs (`IsWinnerBelow`, `IsWinningPairFor`,
`IsWinningPair`) and the Raghavan–Todorčević recursive tree construction
(`exists_homeomorph_rat_encard_le_two_of_isWinningPair`), all under standard Lean axioms.

## Main declarations

- `IsWinnerBelow`, `IsWinningPairFor`, `IsWinningPair`: winning-point and winning-pair predicates
  for a fine normal ideal on `Set.CountableSubset H`, together with `_def`, `@[simp]` `_iff`, and
  monotonicity API lemmas.
- `exists_homeomorph_rat_pairImage_subset_of_isWinningPairFor`,
  `exists_homeomorph_rat_encard_le_two_of_isWinningPair`: the Raghavan–Todorčević recursive tree
  construction yielding a subspace `Y ⊆ X` homeomorphic to `ℚ` on which `c` takes at most two
  colors (`pairImage c Y ⊆ {i, j}`).

## Source correspondence

- `main.tex` (`arXiv:2405.18431`, Section 2 and
  `\label{sectionRT}`):
  - Lexicographic order on finite sequences (`main.tex:313`): `lexLt`.
  - `\label{winnerdefinition}` (`main.tex:617-630`): `IsWinnerBelow`, `IsWinningPairFor`,
    `IsWinningPair`.
  - `\label{RaghavanTodorcevicconstruction}` (`main.tex:632-737`):
    `exists_homeomorph_rat_pairImage_subset_of_isWinningPairFor`,
    `exists_homeomorph_rat_encard_le_two_of_isWinningPair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Filter Function Set TopologicalSpace Topology

/-! ### Winning points and winning pairs -/

section WinningPairs

variable {H X : Type*} {K : ℕ}

/-- A point `x : X` is an `(i, j)`-winner below `B` over `I` if `x = F M` for some `M ∈ B` and
there exists a sequence `T : ℕ → Set (Set.CountableSubset H)` of `I`-positive subsets of `B`
whose values under `F` take color `i` against `x`, lie in `U x k`, and satisfy full
`(i, j)`-saturation `(T l, T k)` for all `k < l`. -/
def IsWinnerBelow (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (B : Set (Set.CountableSubset H)) (i j : Fin K) (x : X) : Prop :=
  ∃ M ∈ B, F M = x ∧
    ∃ T : ℕ → Set (Set.CountableSubset H),
      (∀ k, T k ⊆ B ∧ T k ∉ I) ∧
      (∀ k, ∀ N ∈ T k, colorAt c x (F N) i) ∧
      (∀ k l, k < l → IsSaturated I F c (T l) (T k) i j) ∧
      (∀ k, ∀ N ∈ T k, F N ∈ U x k)

/-- Definitional unfolding of `IsWinnerBelow`. -/
theorem isWinnerBelow_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (B : Set (Set.CountableSubset H)) (i j : Fin K) (x : X) :
    IsWinnerBelow I F c U B i j x =
      (∃ M ∈ B, F M = x ∧
        ∃ T : ℕ → Set (Set.CountableSubset H),
          (∀ k, T k ⊆ B ∧ T k ∉ I) ∧
          (∀ k, ∀ N ∈ T k, colorAt c x (F N) i) ∧
          (∀ k l, k < l → IsSaturated I F c (T l) (T k) i j) ∧
          (∀ k, ∀ N ∈ T k, F N ∈ U x k)) := by
  rfl

/-- Unfolding characterization of `IsWinnerBelow`. -/
@[simp]
theorem isWinnerBelow_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {B : Set (Set.CountableSubset H)} {i j : Fin K} {x : X} :
    IsWinnerBelow I F c U B i j x ↔
      ∃ M ∈ B, F M = x ∧
        ∃ T : ℕ → Set (Set.CountableSubset H),
          (∀ k, T k ⊆ B ∧ T k ∉ I) ∧
          (∀ k, ∀ N ∈ T k, colorAt c x (F N) i) ∧
          (∀ k l, k < l → IsSaturated I F c (T l) (T k) i j) ∧
          (∀ k, ∀ N ∈ T k, F N ∈ U x k) := by
  exact Iff.rfl

/-- Upward monotonicity of `IsWinnerBelow` in the ambient positive set `B`. -/
theorem IsWinnerBelow.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {B B' : Set (Set.CountableSubset H)} {i j : Fin K} {x : X}
    (hBB' : B ⊆ B') (h : IsWinnerBelow I F c U B i j x) :
    IsWinnerBelow I F c U B' i j x := by
  obtain ⟨M, hMB, hFM, T, hTsub, hTcol, hTsat, hTU⟩ := isWinnerBelow_iff.mp h
  exact isWinnerBelow_iff.mpr ⟨M, hBB' hMB, hFM, T,
    fun k ↦ ⟨(hTsub k).1.trans hBB', (hTsub k).2⟩, hTcol, hTsat, hTU⟩

/-- A pair `(A, I)` is an `(i, j)`-winning pair if every `I`-positive subset `B ⊆ A` admits an
`(i, j)`-winner below `B` over `I`. -/
def IsWinningPairFor (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (A : Set (Set.CountableSubset H)) (i j : Fin K) : Prop :=
  ∀ B ⊆ A, B ∉ I → ∃ x : X, IsWinnerBelow I F c U B i j x

/-- Definitional unfolding of `IsWinningPairFor`. -/
theorem isWinningPairFor_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (A : Set (Set.CountableSubset H)) (i j : Fin K) :
    IsWinningPairFor I F c U A i j =
      (∀ B ⊆ A, B ∉ I → ∃ x : X, IsWinnerBelow I F c U B i j x) := by
  rfl

/-- Unfolding characterization of `IsWinningPairFor`. -/
@[simp]
theorem isWinningPairFor_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {A : Set (Set.CountableSubset H)} {i j : Fin K} :
    IsWinningPairFor I F c U A i j ↔
      ∀ B ⊆ A, B ∉ I → ∃ x : X, IsWinnerBelow I F c U B i j x := by
  exact Iff.rfl

/-- Downward heredity of `IsWinningPairFor` to subsets `A' ⊆ A`. -/
theorem IsWinningPairFor.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {A' A : Set (Set.CountableSubset H)} {i j : Fin K}
    (hA'A : A' ⊆ A) (h : IsWinningPairFor I F c U A i j) :
    IsWinningPairFor I F c U A' i j :=
  fun B hBA' hB ↦ h B (hBA'.trans hA'A) hB

/-- A pair `(A, I)` is a winning pair for `c` if it is an `(i, j)`-winning pair for some
`i, j : Fin K`. -/
def IsWinningPair (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (A : Set (Set.CountableSubset H)) : Prop :=
  ∃ i j : Fin K, IsWinningPairFor I F c U A i j

/-- Definitional unfolding of `IsWinningPair`. -/
theorem isWinningPair_def (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (A : Set (Set.CountableSubset H)) :
    IsWinningPair I F c U A = (∃ i j : Fin K, IsWinningPairFor I F c U A i j) := by
  rfl

/-- Unfolding characterization of `IsWinningPair`. -/
@[simp]
theorem isWinningPair_iff {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {A : Set (Set.CountableSubset H)} :
    IsWinningPair I F c U A ↔ ∃ i j : Fin K, IsWinningPairFor I F c U A i j := by
  exact Iff.rfl

/-- An `(i, j)`-winning pair is in particular a winning pair. -/
theorem IsWinningPairFor.isWinningPair {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {A : Set (Set.CountableSubset H)} {i j : Fin K}
    (h : IsWinningPairFor I F c U A i j) : IsWinningPair I F c U A :=
  ⟨i, j, h⟩

/-- Downward heredity of `IsWinningPair` to subsets `A' ⊆ A`. -/
theorem IsWinningPair.mono {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {A' A : Set (Set.CountableSubset H)}
    (hA'A : A' ⊆ A) (h : IsWinningPair I F c U A) :
    IsWinningPair I F c U A' :=
  let ⟨i, j, hij⟩ := isWinningPair_iff.mp h
  ⟨i, j, hij.mono hA'A⟩

end WinningPairs

/-! ### Prefix-respecting enumeration and lexicographic order on `List ℕ` -/

section TreeOrders

private def listsOfWeight : ℕ → List (List ℕ)
  | 0 => [[]]
  | w + 1 => (List.range (w + 1)).flatMap fun a ↦
      (listsOfWeight (w - a)).map (a :: ·)

private lemma mem_listsOfWeight_iff :
    ∀ (w : ℕ) (s : List ℕ), s ∈ listsOfWeight w ↔ s.length + s.sum = w
  | 0, [] => by simp [listsOfWeight]
  | 0, a :: t => by simp [listsOfWeight]
  | w + 1, [] => by
    simp [listsOfWeight]
  | w + 1, a :: t => by
    simp only [listsOfWeight, List.mem_flatMap, List.mem_range, List.mem_map,
      List.cons.injEq, List.length_cons, List.sum_cons]
    constructor
    · rintro ⟨b, hbw, u, hu, rfl, rfl⟩
      have ih := (mem_listsOfWeight_iff (w - b) u).mp hu
      omega
    · intro hsum
      refine ⟨a, by omega, t, (mem_listsOfWeight_iff (w - a) t).mpr (by omega), rfl, rfl⟩

private lemma nodup_listsOfWeight : ∀ w : ℕ, (listsOfWeight w).Nodup
  | 0 => by simp [listsOfWeight]
  | w + 1 => by
    rw [listsOfWeight, List.nodup_flatMap]
    refine ⟨fun a _ ↦ (nodup_listsOfWeight (w - a)).map (List.cons_injective), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab s hsa hsb ↦ ?_
    rw [List.mem_map] at hsa hsb
    obtain ⟨t₁, _, rfl⟩ := hsa
    obtain ⟨t₂, _, hcons⟩ := hsb
    exact hab (List.cons.inj hcons).1.symm

private lemma length_listsOfWeight_pos (w : ℕ) : 0 < (listsOfWeight w).length := by
  refine List.length_pos_of_mem (a := List.replicate w 0) ?_
  rw [mem_listsOfWeight_iff, List.length_replicate, List.sum_replicate, smul_zero, add_zero]

private def weightOffset : ℕ → ℕ
  | 0 => 0
  | w + 1 => weightOffset w + (listsOfWeight w).length

private lemma weightOffset_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    weightOffset w₁ ≤ weightOffset w₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma le_weightOffset (w : ℕ) : w ≤ weightOffset w := by
  induction w with
  | zero => exact le_rfl
  | succ w ih =>
    have hpos := length_listsOfWeight_pos w
    rw [weightOffset]
    omega

private def listCode (s : List ℕ) : ℕ :=
  weightOffset (s.length + s.sum) + (listsOfWeight (s.length + s.sum)).idxOf s

private lemma listCode_nil : listCode [] = 0 := by
  simp [listCode, weightOffset, listsOfWeight]

private lemma listCode_lt_of_weight_lt {s t : List ℕ}
    (hlt : s.length + s.sum < t.length + t.sum) : listCode s < listCode t := by
  let w₁ := s.length + s.sum
  let w₂ := t.length + t.sum
  have hs_mem : s ∈ listsOfWeight w₁ := (mem_listsOfWeight_iff w₁ s).mpr rfl
  have hidx : (listsOfWeight w₁).idxOf s < (listsOfWeight w₁).length :=
    List.idxOf_lt_length_of_mem hs_mem
  have h1 : listCode s < weightOffset (w₁ + 1) := by
    dsimp only [listCode, w₁]
    rw [weightOffset]
    exact Nat.add_lt_add_left hidx _
  have h2 : weightOffset (w₁ + 1) ≤ weightOffset w₂ := weightOffset_mono hlt
  have h3 : weightOffset w₂ ≤ listCode t := Nat.le_add_right _ _
  exact h1.trans_le (h2.trans h3)

private lemma listCode_lt_of_isPrefix_ne {s t : List ℕ} (hp : s <+: t) (hne : s ≠ t) :
    listCode s < listCode t := by
  obtain ⟨u, rfl⟩ := hp
  have hu : u ≠ [] := fun h ↦ hne (by simp [h])
  have hlen : 0 < u.length := List.length_pos_iff.mpr hu
  refine listCode_lt_of_weight_lt ?_
  rw [List.length_append, List.sum_append]
  omega

private lemma listCode_bijective : Bijective listCode := by
  constructor
  · intro s t heq
    rcases lt_trichotomy (s.length + s.sum) (t.length + t.sum) with hlt | hw | hgt
    · exact ((listCode_lt_of_weight_lt hlt).ne heq).elim
    · let l := listsOfWeight (s.length + s.sum)
      have hidx : l.idxOf s = l.idxOf t := by
        have h' : weightOffset (s.length + s.sum) + l.idxOf s =
            weightOffset (s.length + s.sum) + l.idxOf t := by
          simpa [listCode, hw, l] using heq
        exact Nat.add_left_cancel h'
      have hs_mem : s ∈ l := (mem_listsOfWeight_iff _ s).mpr rfl
      have ht_mem : t ∈ l := (mem_listsOfWeight_iff _ t).mpr hw.symm
      have hlen_s : l.idxOf s < l.length := List.idxOf_lt_length_of_mem hs_mem
      have hlen_t : l.idxOf t < l.length := List.idxOf_lt_length_of_mem ht_mem
      have hs_get : l[l.idxOf s] = s := List.getElem_idxOf hlen_s
      have ht_get : l[l.idxOf t] = t := List.getElem_idxOf hlen_t
      have hget : l[l.idxOf s] = l[l.idxOf t] := by congr 1
      exact hs_get.symm.trans (hget.trans ht_get)
    · exact ((listCode_lt_of_weight_lt hgt).ne heq.symm).elim
  · intro n
    have hex : ∃ w : ℕ, n < weightOffset (w + 1) :=
      ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_weightOffset (n + 1))⟩
    let w := Nat.find hex
    have hlt : n < weightOffset (w + 1) := Nat.find_spec hex
    have hle : weightOffset w ≤ n := by
      rcases Nat.eq_zero_or_pos w with hw0 | hwpos
      · simp [hw0, weightOffset]
      · refine le_of_not_gt fun hgt ↦ ?_
        have hlt' : n < weightOffset ((w - 1) + 1) := by
          rwa [Nat.sub_add_cancel hwpos]
        exact Nat.find_min hex (Nat.sub_lt hwpos Nat.one_pos) hlt'
    let k := n - weightOffset w
    have hk_lt : k < (listsOfWeight w).length := by
      rw [weightOffset] at hlt
      omega
    let s := (listsOfWeight w)[k]
    have hs_mem : s ∈ listsOfWeight w := List.getElem_mem hk_lt
    have hw_eq : s.length + s.sum = w := (mem_listsOfWeight_iff w s).mp hs_mem
    have hidx : (listsOfWeight w).idxOf s = k :=
      (nodup_listsOfWeight w).idxOf_getElem k hk_lt
    refine ⟨s, ?_⟩
    dsimp only [listCode]
    rw [hw_eq, hidx]
    omega

private noncomputable def prefixEnum : ℕ ≃ List ℕ :=
  (Equiv.ofBijective listCode listCode_bijective).symm

private lemma prefixEnum_zero : prefixEnum 0 = [] := by
  dsimp only [prefixEnum]
  rw [← listCode_nil]
  exact (Equiv.ofBijective listCode listCode_bijective).symm_apply_apply []

private lemma prefixEnum_symm_lt_of_isPrefix_ne {s t : List ℕ} (hp : s <+: t) (hne : s ≠ t) :
    prefixEnum.symm s < prefixEnum.symm t :=
  listCode_lt_of_isPrefix_ne hp hne

private lemma not_isPrefix_of_lt {m m' : ℕ} (hmm' : m < m') :
    ¬ prefixEnum m' <+: prefixEnum m := by
  intro hp
  have hne : prefixEnum m' ≠ prefixEnum m := fun h ↦ hmm'.ne' (prefixEnum.injective h)
  have hlt := prefixEnum_symm_lt_of_isPrefix_ne hp hne
  simp only [Equiv.symm_apply_apply] at hlt
  exact hmm'.asymm hlt

private lemma isPrefix_of_forall_getElem {s t : List ℕ} (hlen : s.length ≤ t.length)
    (hget : ∀ i : ℕ, ∀ (hi : i < s.length), s[i] = t[i]'(hi.trans_le hlen)) : s <+: t := by
  have htake : t.take s.length = s :=
    List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
      rw [List.getElem_take]
      exact (hget i (by simpa [hlen] using hi)).symm
  have happ : t.take s.length ++ t.drop s.length = t := List.take_append_drop s.length t
  rw [htake] at happ
  exact ⟨t.drop s.length, happ⟩

/-- Strict lexicographic order on incomparable finite sequences of natural numbers: `s` and `t`
differ at some common index `k`, and `s[k] < t[k]` at the first index where they differ. -/
private def lexLt (s t : List ℕ) : Prop :=
  ∃ k : ℕ, ∃ (hs : k < s.length) (ht : k < t.length),
    (∀ m : ℕ, ∀ (hm : m < k), s[m]'(hm.trans hs) = t[m]'(hm.trans ht)) ∧
    s[k]'hs < t[k]'ht

private lemma lexLt_asymm {s t : List ℕ} (hst : lexLt s t) (hts : lexLt t s) : False := by
  obtain ⟨k₁, hs₁, ht₁, heq₁, hlt₁⟩ := hst
  obtain ⟨k₂, ht₂, hs₂, heq₂, hlt₂⟩ := hts
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · have := heq₂ k₁ h
    omega
  · omega
  · have := heq₁ k₂ h
    omega

private lemma not_isPrefix_left_of_lexLt {s t : List ℕ} (h : lexLt s t) : ¬ s <+: t := by
  intro hp
  obtain ⟨k, hs, ht, _, hlt⟩ := h
  have heq : s[k]'hs = t[k]'ht := hp.getElem hs
  omega

private lemma not_isPrefix_right_of_lexLt {s t : List ℕ} (h : lexLt s t) : ¬ t <+: s := by
  intro hp
  obtain ⟨k, hs, ht, _, hlt⟩ := h
  have heq : t[k]'ht = s[k]'hs := hp.getElem ht
  omega

private lemma lexLt_or_lexLt_of_not_isPrefix {s t : List ℕ}
    (hst : ¬ s <+: t) (hts : ¬ t <+: s) : lexLt s t ∨ lexLt t s := by
  classical
  have hex : ∃ k : ℕ, ∃ (hs : k < s.length) (ht : k < t.length), s[k]'hs ≠ t[k]'ht := by
    by_contra! hall
    rcases le_total s.length t.length with hle | hle
    · exact hst (isPrefix_of_forall_getElem hle fun i hi ↦ hall i hi (hi.trans_le hle))
    · exact hts (isPrefix_of_forall_getElem hle fun i hi ↦ (hall i (hi.trans_le hle) hi).symm)
  let k := Nat.find hex
  obtain ⟨hs, ht, hne⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, ∀ (hm : m < k), s[m]'(hm.trans hs) = t[m]'(hm.trans ht) := by
    intro m hm
    by_contra hne_m
    exact Nat.find_min hex hm ⟨hm.trans hs, hm.trans ht, hne_m⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨k, hs, ht, hmin, hlt⟩
  · exact Or.inr ⟨k, ht, hs, fun m hm ↦ (hmin m hm).symm, hgt⟩

private lemma trichotomy_of_not_isPrefix {s t : List ℕ} (hts : ¬ t <+: s) :
    s <+: t ∨ lexLt s t ∨ lexLt t s := by
  by_cases hst : s <+: t
  · exact Or.inl hst
  · exact Or.inr (lexLt_or_lexLt_of_not_isPrefix hst hts)

private lemma lexLt_append_singleton_lt {ρ : List ℕ} {k l : ℕ} (hkl : k < l) :
    lexLt (ρ ++ [k]) (ρ ++ [l]) := by
  refine ⟨ρ.length, by simp, by simp, fun m hm ↦ ?_, by simp [hkl]⟩
  simp [List.getElem_append_left hm]

private lemma lt_of_lexLt_append_singleton {ρ : List ℕ} {k l : ℕ}
    (h : lexLt (ρ ++ [k]) (ρ ++ [l])) : k < l := by
  obtain ⟨idx, hs, ht, _, hlt⟩ := h
  simp only [List.length_append, List.length_singleton] at hs ht
  rcases lt_trichotomy idx ρ.length with hlt_len | rfl | hgt_len
  · rw [List.getElem_append_left hlt_len, List.getElem_append_left hlt_len] at hlt
    exact (lt_irrefl _ hlt).elim
  · simpa using hlt
  · omega

private lemma lexLt_of_lexLt_append_left {s t u : List ℕ} (hnot : ¬ s <+: t)
    (h : lexLt (s ++ u) t) : lexLt s t := by
  obtain ⟨k, hsu, ht, heq, hlt⟩ := h
  have hks : k < s.length := by
    by_contra! hle
    apply hnot
    refine isPrefix_of_forall_getElem (hle.trans ht.le) fun m hm ↦ ?_
    have hm' := heq m (hm.trans_le hle)
    rwa [List.getElem_append_left hm] at hm'
  refine ⟨k, hks, ht, fun m hm ↦ ?_, ?_⟩
  · have hm' := heq m hm
    rwa [List.getElem_append_left (hm.trans hks)] at hm'
  · rwa [List.getElem_append_left hks] at hlt

private lemma lexLt_of_lexLt_append_right {s t u : List ℕ} (hnot : ¬ t <+: s)
    (h : lexLt s (t ++ u)) : lexLt s t := by
  obtain ⟨k, hs, htu, heq, hlt⟩ := h
  have hkt : k < t.length := by
    by_contra! hle
    apply hnot
    refine isPrefix_of_forall_getElem (hle.trans hs.le) fun m hm ↦ ?_
    have hm' := heq m (hm.trans_le hle)
    rw [List.getElem_append_left hm] at hm'
    exact hm'.symm
  refine ⟨k, hs, hkt, fun m hm ↦ ?_, ?_⟩
  · have hm' := heq m hm
    rwa [List.getElem_append_left (hm.trans hkt)] at hm'
  · rwa [List.getElem_append_left hkt] at hlt

end TreeOrders

/-! ### Recursive stage invariant -/

section StageConstruction

private structure RTStage (H X : Type*) {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X)
    (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X)
    (A : Set (Set.CountableSubset H)) (i j : Fin K)
    (σ : ℕ ≃ List ℕ) (n : ℕ) where
  y : ℕ → X
  L : Set (List ℕ)
  h : List ℕ → Set (Set.CountableSubset H)
  inj : ∀ m₁ ≤ n, ∀ m₂ ≤ n, y m₁ = y m₂ → m₁ = m₂
  disj : Disjoint (σ '' Set.Iic n) L
  init_closed : ∀ ρ₁ ρ₂ : List ℕ, ρ₁ <+: ρ₂ → ρ₂ ∈ L ∪ σ '' Set.Iic n → ρ₁ ∈ L ∪ σ '' Set.Iic n
  children_mem : ∀ ρ ∈ σ '' Set.Iic n, ∀ k : ℕ, ρ ++ [k] ∈ L ∪ σ '' Set.Iic n
  terminal : ∀ ρ ∈ L, ∀ ρ' ∈ L ∪ σ '' Set.Iic n, ρ <+: ρ' → ρ = ρ'
  conv : ∀ ρ ∈ σ '' Set.Iic n, ∀ k : ℕ, ρ ++ [k] ∈ σ '' Set.Iic n →
    y (σ.symm (ρ ++ [k])) ∈ U (y (σ.symm ρ)) k
  ramsey : ∀ m ≤ n, ∀ m' ≤ n, m < m' →
    (σ m <+: σ m' → colorAt c (y m) (y m') i) ∧
    (lexLt (σ m) (σ m') → colorAt c (y m) (y m') j) ∧
    (lexLt (σ m') (σ m) → colorAt c (y m) (y m') i)
  h_sub : ∀ ρ ∈ L, h ρ ⊆ A
  h_pos : ∀ ρ ∈ L, h ρ ∉ I
  inj_promise : ∀ ρ ∈ L, ∀ N ∈ h ρ, ∀ m ≤ n, F N ≠ y m
  conv_promise : ∀ ρ ∈ σ '' Set.Iic n, ∀ k : ℕ, ρ ++ [k] ∈ L →
    ∀ N ∈ h (ρ ++ [k]), F N ∈ U (y (σ.symm ρ)) k
  ramsey_ih1 : ∀ ρ₀ ∈ L, ∀ ρ₁ ∈ L, lexLt ρ₀ ρ₁ → IsSaturated I F c (h ρ₁) (h ρ₀) i j
  ramsey_ih2 : ∀ ρ₀ ∈ σ '' Set.Iic n, ∀ ρ₁ ∈ L, ρ₀ <+: ρ₁ →
    ∀ N ∈ h ρ₁, colorAt c (F N) (y (σ.symm ρ₀)) i
  ramsey_ih3 : ∀ ρ₀ ∈ σ '' Set.Iic n, ∀ ρ₁ ∈ L, ¬ ρ₀ <+: ρ₁ → lexLt ρ₀ ρ₁ →
    ∀ N ∈ h ρ₁, colorAt c (F N) (y (σ.symm ρ₀)) j
  ramsey_ih4 : ∀ ρ₀ ∈ σ '' Set.Iic n, ∀ ρ₁ ∈ L, ¬ ρ₀ <+: ρ₁ → lexLt ρ₁ ρ₀ →
    ∀ N ∈ h ρ₁, colorAt c (F N) (y (σ.symm ρ₀)) i

private lemma nonempty_rtStage_zero {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X}
    {A : Set (Set.CountableSubset H)} {i j : Fin K}
    (hA : A ∉ I) (hwin : IsWinningPairFor I F c U A i j) :
    Nonempty (RTStage H X I F c U A i j prefixEnum 0) := by
  obtain ⟨x, hx⟩ := hwin A Subset.rfl hA
  obtain ⟨M, -, -, T, hTsub, hTcol, hTsat, hTU⟩ := isWinnerBelow_iff.mp hx
  let L₀ : Set (List ℕ) := {ρ : List ℕ | ∃ k : ℕ, ρ = [k]}
  let h₀ : List ℕ → Set (Set.CountableSubset H)
    | [k] => T k
    | _ => ∅
  have hB₀ : ∀ ρ : List ℕ, ρ ∈ prefixEnum '' Set.Iic 0 ↔ ρ = [] := by
    intro ρ
    simp only [Set.mem_image, Set.mem_Iic, Nat.le_zero, exists_eq_left, prefixEnum_zero]
    exact eq_comm
  refine ⟨{
    y := fun _ ↦ x
    L := L₀
    h := h₀
    inj := by
      intro m₁ hm₁ m₂ hm₂ _
      omega
    disj := by
      rw [Set.disjoint_left]
      rintro ρ hρB ⟨k, rfl⟩
      rw [hB₀] at hρB
      simp at hρB
    init_closed := by
      rintro ρ₁ ρ₂ hp (⟨k, rfl⟩ | hρ₂B)
      · cases ρ₁ with
        | nil => exact Or.inr ((hB₀ []).mpr rfl)
        | cons a t =>
          have hlen : (a :: t).length ≤ [k].length := hp.length_le
          have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst ht
          obtain ⟨u, hu⟩ := hp
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
          exact Or.inl ⟨k, by rw [hu.1]⟩
      · rw [hB₀] at hρ₂B
        subst hρ₂B
        rw [List.prefix_nil] at hp
        exact Or.inr ((hB₀ _).mpr hp)
    children_mem := by
      intro ρ hρB k
      rw [hB₀] at hρB
      subst hρB
      exact Or.inl ⟨k, rfl⟩
    terminal := by
      rintro ρ ⟨k, rfl⟩ ρ' (⟨l, rfl⟩ | hρ'B) hp
      · obtain ⟨u, hu⟩ := hp
        have hu_nil : u = [] := by
          have := congrArg List.length hu
          simpa using this
        rw [hu_nil, List.append_nil] at hu
        exact hu
      · rw [hB₀] at hρ'B
        subst hρ'B
        rw [List.prefix_nil] at hp
        simp at hp
    conv := by
      intro ρ hρB k hkB
      rw [hB₀] at hkB
      simp at hkB
    ramsey := by
      intro m hm m' hm' hmm'
      omega
    h_sub := by
      rintro _ ⟨k, rfl⟩
      exact (hTsub k).1
    h_pos := by
      rintro _ ⟨k, rfl⟩
      exact (hTsub k).2
    inj_promise := by
      rintro _ ⟨k, rfl⟩ N hN m hm
      exact (ne_of_colorAt (hTcol k N hN)).symm
    conv_promise := by
      intro ρ hρB k hkL N hN
      rw [hB₀] at hρB
      subst hρB
      simpa [h₀] using hTU k N hN
    ramsey_ih1 := by
      rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hlex
      have hkl : k < l := by
        have h' : lexLt ([] ++ [k]) ([] ++ [l]) := hlex
        exact lt_of_lexLt_append_singleton h'
      exact hTsat k l hkl
    ramsey_ih2 := by
      intro ρ₀ hρ₀B ρ₁ hρ₁L _ N hN
      rw [hB₀] at hρ₀B
      subst hρ₀B
      rcases hρ₁L with ⟨k, rfl⟩
      exact colorAt_symm (hTcol k N hN)
    ramsey_ih3 := by
      intro ρ₀ hρ₀B ρ₁ hρ₁L hnot _ _ _
      rw [hB₀] at hρ₀B
      subst hρ₀B
      exact (hnot (List.nil_prefix)).elim
    ramsey_ih4 := by
      intro ρ₀ hρ₀B ρ₁ hρ₁L hnot _ _ _
      rw [hB₀] at hρ₀B
      subst hρ₀B
      exact (hnot (List.nil_prefix)).elim
  }⟩

private lemma exists_rtStage_step {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hcc : I.IsCountablyComplete)
    {F : Set.CountableSubset H → X}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X}
    {A : Set (Set.CountableSubset H)} {i j : Fin K}
    (hwin : IsWinningPairFor I F c U A i j)
    (n : ℕ) (s : RTStage H X I F c U A i j prefixEnum n) :
    ∃ s' : RTStage H X I F c U A i j prefixEnum (n + 1), ∀ m ≤ n, s'.y m = s.y m := by
  classical
  let τ : List ℕ := prefixEnum (n + 1)
  have hτ_ne_nil : τ ≠ [] := by
    intro hnil
    have heq : prefixEnum (n + 1) = prefixEnum 0 := hnil.trans prefixEnum_zero.symm
    exact Nat.succ_ne_zero n (prefixEnum.injective heq)
  have hτ_not_B : τ ∉ prefixEnum '' Set.Iic n := by
    rintro ⟨m, hm, hm_eq⟩
    rw [Set.mem_Iic] at hm
    have := prefixEnum.injective hm_eq
    omega
  have hτ_mem_L : τ ∈ s.L := by
    let r := τ.dropLast
    let k := τ.getLast hτ_ne_nil
    have hτ_eq : r ++ [k] = τ := List.dropLast_append_getLast hτ_ne_nil
    have hr_pref : r <+: τ := ⟨[k], hτ_eq⟩
    have hr_ne : r ≠ τ := by
      intro heq
      have := congrArg List.length hτ_eq
      rw [heq] at this
      simp at this
    have hr_lt : prefixEnum.symm r < n + 1 := by
      simpa only [τ, Equiv.symm_apply_apply] using
        prefixEnum_symm_lt_of_isPrefix_ne hr_pref hr_ne
    have hr_B : r ∈ prefixEnum '' Set.Iic n :=
      ⟨prefixEnum.symm r, Nat.le_of_lt_succ hr_lt, prefixEnum.apply_symm_apply r⟩
    have hmem : τ ∈ s.L ∪ prefixEnum '' Set.Iic n := hτ_eq ▸ s.children_mem r hr_B k
    exact hmem.resolve_right hτ_not_B
  let B : Set (Set.CountableSubset H) := s.h τ
  have hB_sub : B ⊆ A := s.h_sub τ hτ_mem_L
  have hB_pos : B ∉ I := s.h_pos τ hτ_mem_L
  let P : List ℕ → Set.CountableSubset H → Prop := fun ρ M ↦
    ρ ∈ s.L \ {τ} →
      (lexLt τ ρ → ExistsIdeal I (s.h ρ) fun N ↦ colorAt c (F M) (F N) j) ∧
      (lexLt ρ τ → ExistsIdeal I (s.h ρ) fun N ↦ colorAt c (F M) (F N) i)
  have hP_forall : ∀ ρ : List ℕ, ForallIdeal I B (P ρ) := by
    intro ρ
    by_cases hρ : ρ ∈ s.L \ {τ}
    · have hρL : ρ ∈ s.L := hρ.1
      have hρ_ne : ρ ≠ τ := hρ.2
      have hρ_pos : s.h ρ ∉ I := s.h_pos ρ hρL
      have hleft : ForallIdeal I B fun M ↦
          lexLt τ ρ → ExistsIdeal I (s.h ρ) fun N ↦ colorAt c (F M) (F N) j := by
        by_cases hlex : lexLt τ ρ
        · have hsat : IsSaturated I F c (s.h ρ) B i j := s.ramsey_ih1 τ hτ_mem_L ρ hρL hlex
          have hf := hsat.forallIdeal_right hρ_pos
          refine hf.mono fun M _ hM _ ↦ hM.mono fun N _ hN ↦ colorAt_symm hN
        · rw [forallIdeal_iff]
          have hemp : {M ∈ B | ¬ (lexLt τ ρ →
              ExistsIdeal I (s.h ρ) fun N ↦ colorAt c (F M) (F N) j)} = ∅ := by
            ext M
            simp [hlex]
          rw [hemp]
          exact I.bot_mem
      have hright : ForallIdeal I B fun M ↦
          lexLt ρ τ → ExistsIdeal I (s.h ρ) fun N ↦ colorAt c (F M) (F N) i := by
        by_cases hlex : lexLt ρ τ
        · have hsat : IsSaturated I F c B (s.h ρ) i j := s.ramsey_ih1 ρ hρL τ hτ_mem_L hlex
          have hf := hsat.forallIdeal_left hρ_pos
          refine hf.mono fun M _ hM _ ↦ hM
        · rw [forallIdeal_iff]
          have hemp : {M ∈ B | ¬ (lexLt ρ τ →
              ExistsIdeal I (s.h ρ) fun N ↦ colorAt c (F M) (F N) i)} = ∅ := by
            ext M
            simp [hlex]
          rw [hemp]
          exact I.bot_mem
      exact (hleft.and hright).mono fun M _ hM _ ↦ hM
    · rw [forallIdeal_iff]
      have hemp : {M ∈ B | ¬ P ρ M} = ∅ := by
        ext M
        simp only [P, Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hnot
        exact hnot fun hmem ↦ (hρ hmem).elim
      rw [hemp]
      exact I.bot_mem
  have hP_iInter : ForallIdeal I B fun M ↦ ∀ ρ : List ℕ, P ρ M :=
    ForallIdeal.iInter hcc hP_forall
  let C : Set (Set.CountableSubset H) := {M ∈ B | ∀ ρ : List ℕ, P ρ M}
  have hC_sub : C ⊆ B := Set.sep_subset B _
  have hC_pos : C ∉ I := hP_iInter.nonempty_setOf hB_pos
  obtain ⟨y_next, hy_next⟩ := hwin C (hC_sub.trans hB_sub) hC_pos
  obtain ⟨M₀, hM₀C, hFM₀, T, hTsub, hTcol, hTsat, hTU⟩ := isWinnerBelow_iff.mp hy_next
  have hM₀B : M₀ ∈ B := hC_sub hM₀C
  let y' : ℕ → X := fun m ↦ if m ≤ n then s.y m else y_next
  have hy'_le : ∀ m ≤ n, y' m = s.y m := fun m hm ↦ by simp [y', hm]
  have hy'_succ : y' (n + 1) = y_next := by simp [y']
  have hy'_τ : y' (prefixEnum.symm τ) = y_next := by
    simp only [τ, Equiv.symm_apply_apply]
    exact hy'_succ
  let L' : Set (List ℕ) := (s.L \ {τ}) ∪ {ρ : List ℕ | ∃ k : ℕ, ρ = τ ++ [k]}
  let h' : List ℕ → Set (Set.CountableSubset H) := fun ρ ↦
    match ρ.reverse with
    | k :: r =>
      if r.reverse = τ then T k
      else if ρ ∈ s.L \ {τ} then
        if lexLt τ ρ then {N ∈ s.h ρ | colorAt c (F N) y_next j}
        else {N ∈ s.h ρ | colorAt c (F N) y_next i}
      else ∅
    | [] => ∅
  have hh'_child : ∀ k : ℕ, h' (τ ++ [k]) = T k := fun k ↦ by
    simp [h']
  have hh'_old : ∀ ρ ∈ s.L \ {τ}, h' ρ =
      if lexLt τ ρ then {N ∈ s.h ρ | colorAt c (F N) y_next j}
      else {N ∈ s.h ρ | colorAt c (F N) y_next i} := by
    intro ρ hρ
    have hρ_ne_nil : ρ ≠ [] := by
      intro hnil
      have h0 : [] ∈ prefixEnum '' Set.Iic n := ⟨0, Nat.zero_le n, prefixEnum_zero⟩
      exact Set.disjoint_left.mp s.disj h0 (hnil ▸ hρ.1)
    have hrev_ne_nil : ρ.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hρ_ne_nil
    cases hrev : ρ.reverse with
    | nil => exact (hrev_ne_nil hrev).elim
    | cons k r =>
      have hρ_eq : ρ = r.reverse ++ [k] := by
        simpa [hrev] using (List.reverse_reverse ρ).symm
      have hr_ne : r.reverse ≠ τ := by
        intro hreq
        have hpref : τ <+: ρ := ⟨[k], by rw [← hreq, ← hρ_eq]⟩
        exact hρ.2 (s.terminal τ hτ_mem_L ρ (Or.inl hρ.1) hpref).symm
      dsimp only [h']
      rw [hrev]
      dsimp only
      rw [ite_eq_right_iff.mpr fun heq ↦ (hr_ne heq).elim]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hρ).elim
  have hh'_old_sub : ∀ ρ ∈ s.L \ {τ}, h' ρ ⊆ s.h ρ := by
    intro ρ hρ
    rw [hh'_old ρ hρ]
    split_ifs <;> exact Set.sep_subset _ _
  have hB'_eq : prefixEnum '' Set.Iic (n + 1) = (prefixEnum '' Set.Iic n) ∪ {τ} := by
    ext ρ
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, τ]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact Or.inl ⟨m, Nat.lt_succ_iff.mp hlt, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨m, hm, rfl⟩ | rfl)
      · exact ⟨m, Nat.le_trans hm (Nat.le_succ n), rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
  have hLB'_eq : L' ∪ prefixEnum '' Set.Iic (n + 1) =
      (s.L ∪ prefixEnum '' Set.Iic n) ∪ {ρ : List ℕ | ∃ k : ℕ, ρ = τ ++ [k]} := by
    ext ρ
    simp only [L', hB'_eq, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    by_cases hρτ : ρ = τ
    · subst hρτ
      simp [hτ_mem_L]
    · tauto
  refine ⟨{
    y := y'
    L := L'
    h := h'
    inj := by
      intro m₁ hm₁ m₂ hm₂ heq
      rcases le_or_gt m₁ n with h1 | h1 <;> rcases le_or_gt m₂ n with h2 | h2
      · exact s.inj m₁ h1 m₂ h2 (by simpa [hy'_le m₁ h1, hy'_le m₂ h2] using heq)
      · have hm₂_eq : m₂ = n + 1 := by omega
        subst hm₂_eq
        rw [hy'_le m₁ h1, hy'_succ, ← hFM₀] at heq
        exact (s.inj_promise τ hτ_mem_L M₀ hM₀B m₁ h1 heq.symm).elim
      · have hm₁_eq : m₁ = n + 1 := by omega
        subst hm₁_eq
        rw [hy'_le m₂ h2, hy'_succ, ← hFM₀] at heq
        exact (s.inj_promise τ hτ_mem_L M₀ hM₀B m₂ h2 heq).elim
      · omega
    disj := by
      rw [Set.disjoint_left]
      intro ρ hρB hρL
      rw [hB'_eq] at hρB
      rcases hρL with ⟨hρL, hρ_ne⟩ | ⟨k, rfl⟩
      · rcases hρB with hρBn | rfl
        · exact Set.disjoint_left.mp s.disj hρBn hρL
        · exact hρ_ne rfl
      · rcases hρB with ⟨m, hm, hm_eq⟩ | heq
        · rw [Set.mem_Iic] at hm
          have hp : τ <+: τ ++ [k] := ⟨[k], rfl⟩
          have hne : τ ≠ τ ++ [k] := by
            intro h
            have := congrArg List.length h
            simp at this
          have hlt := prefixEnum_symm_lt_of_isPrefix_ne hp hne
          rw [← hm_eq] at hlt
          simp only [τ, Equiv.symm_apply_apply] at hlt
          omega
        · have := congrArg List.length heq
          simp at this
    init_closed := by
      intro ρ₁ ρ₂ hp hρ₂
      rw [hLB'_eq] at hρ₂ ⊢
      rcases hρ₂ with hρ₂_old | ⟨k, rfl⟩
      · exact Or.inl (s.init_closed ρ₁ ρ₂ hp hρ₂_old)
      · rcases eq_or_ne ρ₁ (τ ++ [k]) with rfl | hne
        · exact Or.inr ⟨k, rfl⟩
        · have hlen : ρ₁.length ≤ τ.length := by
            have h1 : ρ₁.length ≤ (τ ++ [k]).length := hp.length_le
            have hne_len : ρ₁.length ≠ (τ ++ [k]).length := fun heq ↦
              hne (hp.eq_of_length heq)
            simp only [List.length_append, List.length_singleton] at h1 hne_len
            omega
          have hp' : ρ₁ <+: τ := (List.isPrefix_append_of_length hlen).mp hp
          exact Or.inl (s.init_closed ρ₁ τ hp' (Or.inl hτ_mem_L))
    children_mem := by
      intro ρ hρB k
      rw [hB'_eq] at hρB
      rw [hLB'_eq]
      rcases hρB with hρBn | rfl
      · exact Or.inl (s.children_mem ρ hρBn k)
      · exact Or.inr ⟨k, rfl⟩
    terminal := by
      intro ρ hρL ρ' hρ' hp
      rw [hLB'_eq] at hρ'
      rcases hρL with ⟨hρL, hρ_ne⟩ | ⟨k, rfl⟩
      · rcases hρ' with hρ'_old | ⟨l, rfl⟩
        · exact s.terminal ρ hρL ρ' hρ'_old hp
        · rcases eq_or_ne ρ (τ ++ [l]) with rfl | hne
          · exfalso
            have hpref : τ <+: τ ++ [l] := ⟨[l], rfl⟩
            have heq := s.terminal τ hτ_mem_L (τ ++ [l]) (Or.inl hρL) hpref
            have := congrArg List.length heq
            simp at this
          · have hlen : ρ.length ≤ τ.length := by
              have h1 : ρ.length ≤ (τ ++ [l]).length := hp.length_le
              have hne_len : ρ.length ≠ (τ ++ [l]).length := fun heq ↦
                hne (hp.eq_of_length heq)
              simp only [List.length_append, List.length_singleton] at h1 hne_len
              omega
            have hp' : ρ <+: τ := (List.isPrefix_append_of_length hlen).mp hp
            exact (hρ_ne (s.terminal ρ hρL τ (Or.inl hτ_mem_L) hp')).elim
      · rcases hρ' with hρ'_old | ⟨l, rfl⟩
        · exfalso
          have hp' : τ <+: ρ' := List.IsPrefix.trans ⟨[k], rfl⟩ hp
          have heq := s.terminal τ hτ_mem_L ρ' hρ'_old hp'
          have hlen1 : (τ ++ [k]).length ≤ ρ'.length := hp.length_le
          have hlen2 : ρ'.length = τ.length := congrArg List.length heq.symm
          simp at hlen1 hlen2
          omega
        · have hlen : (τ ++ [k]).length = (τ ++ [l]).length := by simp
          exact hp.eq_of_length hlen
    conv := by
      intro ρ hρB k hkB
      rw [hB'_eq] at hρB hkB
      have hρ_Bn : ρ ∈ prefixEnum '' Set.Iic n := by
        rcases hρB with hρBn | rfl
        · exact hρBn
        · exfalso
          rcases hkB with ⟨m, hm, hm_eq⟩ | heq
          · rw [Set.mem_Iic] at hm
            have hp : τ <+: τ ++ [k] := ⟨[k], rfl⟩
            have hne : τ ≠ τ ++ [k] := by
              intro h
              have := congrArg List.length h
              simp at this
            have hlt := prefixEnum_symm_lt_of_isPrefix_ne hp hne
            rw [← hm_eq] at hlt
            simp only [τ, Equiv.symm_apply_apply] at hlt
            omega
          · have := congrArg List.length heq
            simp at this
      rcases hρ_Bn with ⟨m, hm, hm_eq⟩
      have hm_symm : prefixEnum.symm ρ = m := by
        rw [← hm_eq, Equiv.symm_apply_apply]
      rcases hkB with ⟨m', hm', hm'_eq⟩ | heq
      · have hm'_symm : prefixEnum.symm (ρ ++ [k]) = m' := by
          rw [← hm'_eq, Equiv.symm_apply_apply]
        rw [hm_symm, hm'_symm, hy'_le m hm, hy'_le m' hm', ← hm_symm, ← hm'_symm]
        exact s.conv ρ ⟨m, hm, hm_eq⟩ k ⟨m', hm', hm'_eq⟩
      · have hkL : ρ ++ [k] ∈ s.L := heq ▸ hτ_mem_L
        rw [hm_symm, hy'_le m hm, ← hm_symm, heq, hy'_τ, ← hFM₀]
        exact s.conv_promise ρ ⟨m, hm, hm_eq⟩ k hkL M₀ (heq.symm ▸ hM₀B)
    ramsey := by
      intro m hm m' hm' hmm'
      rcases le_or_gt m' n with hm'n | hm'gt
      · have hmn : m ≤ n := hmm'.le.trans hm'n
        rw [hy'_le m hmn, hy'_le m' hm'n]
        exact s.ramsey m hmn m' hm'n hmm'
      · have hm'_eq : m' = n + 1 := by omega
        subst hm'_eq
        have hmn : m ≤ n := Nat.lt_succ_iff.mp hmm'
        rw [hy'_le m hmn, hy'_succ, ← hFM₀]
        have hm_B : prefixEnum m ∈ prefixEnum '' Set.Iic n := ⟨m, hmn, rfl⟩
        have hm_symm : prefixEnum.symm (prefixEnum m) = m := prefixEnum.symm_apply_apply m
        refine ⟨fun hp ↦ ?_, fun hlex ↦ ?_, fun hlex ↦ ?_⟩
        · exact colorAt_symm (hm_symm ▸ s.ramsey_ih2 (prefixEnum m) hm_B τ hτ_mem_L hp M₀ hM₀B)
        · have hnot : ¬ prefixEnum m <+: τ := not_isPrefix_left_of_lexLt hlex
          exact colorAt_symm
            (hm_symm ▸ s.ramsey_ih3 (prefixEnum m) hm_B τ hτ_mem_L hnot hlex M₀ hM₀B)
        · have hnot : ¬ prefixEnum m <+: τ := not_isPrefix_right_of_lexLt hlex
          exact colorAt_symm
            (hm_symm ▸ s.ramsey_ih4 (prefixEnum m) hm_B τ hτ_mem_L hnot hlex M₀ hM₀B)
    h_sub := by
      rintro ρ (hρ | ⟨k, rfl⟩)
      · exact (hh'_old_sub ρ hρ).trans (s.h_sub ρ hρ.1)
      · rw [hh'_child]
        exact (hTsub k).1.trans (hC_sub.trans hB_sub)
    h_pos := by
      rintro ρ (hρ | ⟨k, rfl⟩)
      · rw [hh'_old ρ hρ]
        have hspec := hM₀C.2 ρ hρ
        have hnot_τ : ¬ τ <+: ρ := fun hp ↦
          hρ.2 (s.terminal τ hτ_mem_L ρ (Or.inl hρ.1) hp).symm
        have hnot_ρ : ¬ ρ <+: τ := fun hp ↦
          hρ.2 (s.terminal ρ hρ.1 τ (Or.inl hτ_mem_L) hp)
        split_ifs with hlex
        · have h1 := hspec.1 hlex
          rw [existsIdeal_iff, hFM₀] at h1
          have heq : {N ∈ s.h ρ | colorAt c y_next (F N) j} =
              {N ∈ s.h ρ | colorAt c (F N) y_next j} := by
            ext N
            simp only [Set.mem_sep_iff, colorAt_comm]
          exact heq ▸ h1
        · have hlex' : lexLt ρ τ :=
            (lexLt_or_lexLt_of_not_isPrefix hnot_τ hnot_ρ).resolve_left hlex
          have h2 := hspec.2 hlex'
          rw [existsIdeal_iff, hFM₀] at h2
          have heq : {N ∈ s.h ρ | colorAt c y_next (F N) i} =
              {N ∈ s.h ρ | colorAt c (F N) y_next i} := by
            ext N
            simp only [Set.mem_sep_iff, colorAt_comm]
          exact heq ▸ h2
      · rw [hh'_child]
        exact (hTsub k).2
    inj_promise := by
      rintro ρ (hρ | ⟨k, rfl⟩) N hN m hm
      · rcases le_or_gt m n with hmn | hmgt
        · rw [hy'_le m hmn]
          exact s.inj_promise ρ hρ.1 N (hh'_old_sub ρ hρ hN) m hmn
        · have hm_eq : m = n + 1 := by omega
          subst hm_eq
          rw [hy'_succ]
          rw [hh'_old ρ hρ] at hN
          split_ifs at hN with hlex
          · exact ne_of_colorAt hN.2
          · exact ne_of_colorAt hN.2
      · rw [hh'_child] at hN
        rcases le_or_gt m n with hmn | hmgt
        · rw [hy'_le m hmn]
          exact s.inj_promise τ hτ_mem_L N (hC_sub ((hTsub k).1 hN)) m hmn
        · have hm_eq : m = n + 1 := by omega
          subst hm_eq
          rw [hy'_succ]
          exact (ne_of_colorAt (hTcol k N hN)).symm
    conv_promise := by
      intro ρ hρB k hkL N hN
      rw [hB'_eq] at hρB
      rcases hkL with hkL_old | ⟨m, hm_eq⟩
      · have hρBn : ρ ∈ prefixEnum '' Set.Iic n := by
          rcases hρB with hρBn | rfl
          · exact hρBn
          · exfalso
            have hp : τ <+: τ ++ [k] := ⟨[k], rfl⟩
            have heq := s.terminal τ hτ_mem_L (τ ++ [k]) (Or.inl hkL_old.1) hp
            have := congrArg List.length heq
            simp at this
        rcases hρBn with ⟨m, hm, hm_eq⟩
        have hm_symm : prefixEnum.symm ρ = m := by rw [← hm_eq, Equiv.symm_apply_apply]
        rw [hm_symm, hy'_le m hm, ← hm_symm]
        exact s.conv_promise ρ ⟨m, hm, hm_eq⟩ k hkL_old.1 N
          (hh'_old_sub (ρ ++ [k]) hkL_old hN)
      · have hρ_eq : ρ = τ ∧ k = m := by
          have hlen : ρ.length = τ.length := by
            have := congrArg List.length hm_eq
            simpa using this
          have h1 : ρ = τ := by
            have := congrArg (List.take τ.length) hm_eq
            simpa [hlen] using this
          subst h1
          exact ⟨rfl, by simpa using hm_eq⟩
        rcases hρ_eq with ⟨rfl, rfl⟩
        rw [hh'_child] at hN
        rw [hy'_τ]
        exact hTU k N hN
    ramsey_ih1 := by
      rintro ρ₀ (hρ₀ | ⟨k, rfl⟩) ρ₁ (hρ₁ | ⟨l, rfl⟩) hlex
      · exact (s.ramsey_ih1 ρ₀ hρ₀.1 ρ₁ hρ₁.1 hlex).mono
          (hh'_old_sub ρ₁ hρ₁) (hh'_old_sub ρ₀ hρ₀)
      · have hnot : ¬ τ <+: ρ₀ := fun hp ↦
          hρ₀.2 (s.terminal τ hτ_mem_L ρ₀ (Or.inl hρ₀.1) hp).symm
        have hlex' : lexLt ρ₀ τ := lexLt_of_lexLt_append_right hnot hlex
        rw [hh'_child]
        exact (s.ramsey_ih1 ρ₀ hρ₀.1 τ hτ_mem_L hlex').mono
          ((hTsub l).1.trans hC_sub) (hh'_old_sub ρ₀ hρ₀)
      · have hnot : ¬ τ <+: ρ₁ := fun hp ↦
          hρ₁.2 (s.terminal τ hτ_mem_L ρ₁ (Or.inl hρ₁.1) hp).symm
        have hlex' : lexLt τ ρ₁ := lexLt_of_lexLt_append_left hnot hlex
        rw [hh'_child]
        exact (s.ramsey_ih1 τ hτ_mem_L ρ₁ hρ₁.1 hlex').mono
          (hh'_old_sub ρ₁ hρ₁) ((hTsub k).1.trans hC_sub)
      · have hkl : k < l := lt_of_lexLt_append_singleton hlex
        rw [hh'_child, hh'_child]
        exact hTsat k l hkl
    ramsey_ih2 := by
      intro ρ₀ hρ₀B ρ₁ hρ₁L hp N hN
      rw [hB'_eq] at hρ₀B
      rcases hρ₀B with hρ₀Bn | rfl
      · rcases hρ₀Bn with ⟨m, hm, hm_eq⟩
        have hm_symm : prefixEnum.symm ρ₀ = m := by rw [← hm_eq, Equiv.symm_apply_apply]
        rw [hm_symm, hy'_le m hm, ← hm_symm]
        rcases hρ₁L with hρ₁_old | ⟨k, rfl⟩
        · exact s.ramsey_ih2 ρ₀ ⟨m, hm, hm_eq⟩ ρ₁ hρ₁_old.1 hp N
            (hh'_old_sub ρ₁ hρ₁_old hN)
        · rw [hh'_child] at hN
          have hne : ρ₀ ≠ τ ++ [k] := by
            intro heq
            rw [Set.mem_Iic] at hm
            have hp' : τ <+: τ ++ [k] := ⟨[k], rfl⟩
            have hlt := prefixEnum_symm_lt_of_isPrefix_ne hp' (by
              intro h; have := congrArg List.length h; simp at this)
            rw [← heq, hm_symm] at hlt
            simp only [τ, Equiv.symm_apply_apply] at hlt
            omega
          have hlen : ρ₀.length ≤ τ.length := by
            have h1 : ρ₀.length ≤ (τ ++ [k]).length := hp.length_le
            have hne_len : ρ₀.length ≠ (τ ++ [k]).length := fun heq ↦
              hne (hp.eq_of_length heq)
            simp only [List.length_append, List.length_singleton] at h1 hne_len
            omega
          have hp' : ρ₀ <+: τ := (List.isPrefix_append_of_length hlen).mp hp
          exact s.ramsey_ih2 ρ₀ ⟨m, hm, hm_eq⟩ τ hτ_mem_L hp' N (hC_sub ((hTsub k).1 hN))
      · rcases hρ₁L with hρ₁_old | ⟨k, rfl⟩
        · exfalso
          exact hρ₁_old.2 (s.terminal τ hτ_mem_L ρ₁ (Or.inl hρ₁_old.1) hp).symm
        · rw [hh'_child] at hN
          rw [hy'_τ]
          exact colorAt_symm (hTcol k N hN)
    ramsey_ih3 := by
      intro ρ₀ hρ₀B ρ₁ hρ₁L hnot hlex N hN
      rw [hB'_eq] at hρ₀B
      rcases hρ₀B with hρ₀Bn | rfl
      · rcases hρ₀Bn with ⟨m, hm, hm_eq⟩
        have hm_symm : prefixEnum.symm ρ₀ = m := by rw [← hm_eq, Equiv.symm_apply_apply]
        rw [hm_symm, hy'_le m hm, ← hm_symm]
        rcases hρ₁L with hρ₁_old | ⟨k, rfl⟩
        · exact s.ramsey_ih3 ρ₀ ⟨m, hm, hm_eq⟩ ρ₁ hρ₁_old.1 hnot hlex N
            (hh'_old_sub ρ₁ hρ₁_old hN)
        · rw [hh'_child] at hN
          have hnot_τ : ¬ ρ₀ <+: τ := fun hp ↦ hnot (hp.trans ⟨[k], rfl⟩)
          have hnot_ρ₀ : ¬ τ <+: ρ₀ := fun hp ↦ by
            have heq := s.terminal τ hτ_mem_L ρ₀ (Or.inr ⟨m, hm, hm_eq⟩) hp
            exact hτ_not_B (heq ▸ ⟨m, hm, hm_eq⟩)
          have hlex' : lexLt ρ₀ τ := lexLt_of_lexLt_append_right hnot_ρ₀ hlex
          exact s.ramsey_ih3 ρ₀ ⟨m, hm, hm_eq⟩ τ hτ_mem_L hnot_τ hlex' N
            (hC_sub ((hTsub k).1 hN))
      · rcases hρ₁L with hρ₁_old | ⟨k, rfl⟩
        · rw [hh'_old ρ₁ hρ₁_old] at hN
          rw [ite_eq_left_iff.mpr fun h ↦ (h hlex).elim] at hN
          rw [hy'_τ]
          exact hN.2
        · exfalso
          exact hnot ⟨[k], rfl⟩
    ramsey_ih4 := by
      intro ρ₀ hρ₀B ρ₁ hρ₁L hnot hlex N hN
      rw [hB'_eq] at hρ₀B
      rcases hρ₀B with hρ₀Bn | rfl
      · rcases hρ₀Bn with ⟨m, hm, hm_eq⟩
        have hm_symm : prefixEnum.symm ρ₀ = m := by rw [← hm_eq, Equiv.symm_apply_apply]
        rw [hm_symm, hy'_le m hm, ← hm_symm]
        rcases hρ₁L with hρ₁_old | ⟨k, rfl⟩
        · exact s.ramsey_ih4 ρ₀ ⟨m, hm, hm_eq⟩ ρ₁ hρ₁_old.1 hnot hlex N
            (hh'_old_sub ρ₁ hρ₁_old hN)
        · rw [hh'_child] at hN
          have hnot_τ : ¬ ρ₀ <+: τ := fun hp ↦ hnot (hp.trans ⟨[k], rfl⟩)
          have hnot_ρ₀ : ¬ τ <+: ρ₀ := fun hp ↦ by
            have heq := s.terminal τ hτ_mem_L ρ₀ (Or.inr ⟨m, hm, hm_eq⟩) hp
            exact hτ_not_B (heq ▸ ⟨m, hm, hm_eq⟩)
          have hlex' : lexLt τ ρ₀ := lexLt_of_lexLt_append_left hnot_ρ₀ hlex
          exact s.ramsey_ih4 ρ₀ ⟨m, hm, hm_eq⟩ τ hτ_mem_L hnot_τ hlex' N
            (hC_sub ((hTsub k).1 hN))
      · rcases hρ₁L with hρ₁_old | ⟨k, rfl⟩
        · rw [hh'_old ρ₁ hρ₁_old] at hN
          have hnot_lex : ¬ lexLt τ ρ₁ := fun h ↦ lexLt_asymm h hlex
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot_lex h).elim] at hN
          rw [hy'_τ]
          exact hN.2
        · exfalso
          exact hnot ⟨[k], rfl⟩
  }, hy'_le⟩

end StageConstruction

/-! ### Main Raghavan–Todorčević construction -/

section RaghavanTodorcevicTheorem

private lemma secondCountableTopology_of_hasPointCountableBasis_of_countable
    {Y : Type*} [TopologicalSpace Y] (hpcb : HasPointCountableBasis Y) [Countable Y] :
    SecondCountableTopology Y := by
  obtain ⟨ℬ, hℬ_basis, hℬ_cnt⟩ := hasPointCountableBasis_iff.mp hpcb
  let ℬ₀ : Set (Set Y) := ⋃ y : Y, {V ∈ ℬ | y ∈ V}
  have hℬ₀_cnt : ℬ₀.Countable := Set.countable_iUnion hℬ_cnt
  have hℬ₀_basis : TopologicalSpace.IsTopologicalBasis ℬ₀ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hV ↦ ?_) ?_
    · obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hV
      exact hℬ_basis.isOpen hy.1
    · intro y V hyV hVo
      obtain ⟨W, hWℬ, hyW, hWV⟩ := hℬ_basis.exists_subset_of_mem_open hyV hVo
      exact ⟨W, Set.mem_iUnion.mpr ⟨y, hWℬ, hyW⟩, hyW, hWV⟩
  exact hℬ₀_basis.secondCountableTopology hℬ₀_cnt

/-- Strong form of the Raghavan–Todorčević construction: if `(A, I)` is an `(i, j)`-winning pair
for `c` on a `T₃` space with a point-countable basis, then there exists a subspace `Y ⊆ X`
homeomorphic to `ℚ` such that `pairImage c Y ⊆ {i, j}`. -/
theorem exists_homeomorph_rat_pairImage_subset_of_isWinningPairFor
    {X : Type*} [TopologicalSpace X] [T3Space X]
    {ℬ : Set (Set X)} (hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ)
    (hℬ_cnt : ∀ x : X, {V ∈ ℬ | x ∈ V}.Countable)
    {H : Type*} {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineNormalIdeal I)
    {F : Set.CountableSubset H → X} {K : ℕ}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X}
    (hU : ∀ x : X, (∀ k, U x k ∈ ℬ ∧ x ∈ U x k) ∧ (∀ V ∈ ℬ, x ∈ V → ∃ k, U x k = V))
    {A : Set (Set.CountableSubset H)} (hA : A ∉ I) {i j : Fin K}
    (hwin : IsWinningPairFor I F c U A i j) :
    ∃ Y : Set X, Nonempty (Y ≃ₜ ℚ) ∧ pairImage c Y ⊆ ({i, j} : Set (Fin K)) := by
  classical
  let s₀ : RTStage H X I F c U A i j prefixEnum 0 :=
    Classical.choice (nonempty_rtStage_zero hA hwin)
  let seq : ∀ n : ℕ, RTStage H X I F c U A i j prefixEnum n :=
    Nat.rec s₀ fun n s ↦ (exists_rtStage_step hI.isCountablyComplete hwin n s).choose
  have hseq_step : ∀ n m, m ≤ n → (seq (n + 1)).y m = (seq n).y m := fun n m hm ↦
    (exists_rtStage_step hI.isCountablyComplete hwin n (seq n)).choose_spec m hm
  have hseq_le : ∀ {m n : ℕ}, m ≤ n → (seq n).y m = (seq m).y m := by
    intro m n hmn
    induction hmn with
    | refl => rfl
    | step hle ih => exact (hseq_step _ m hle).trans ih
  let y : ℕ → X := fun n ↦ (seq n).y n
  have hy_inj : Function.Injective y := by
    intro m₁ m₂ heq
    let n := max m₁ m₂
    have h1 : (seq n).y m₁ = y m₁ := hseq_le (le_max_left m₁ m₂)
    have h2 : (seq n).y m₂ = y m₂ := hseq_le (le_max_right m₁ m₂)
    exact (seq n).inj m₁ (le_max_left m₁ m₂) m₂ (le_max_right m₁ m₂)
      (h1.trans (heq.trans h2.symm))
  let Y : Set X := Set.range y
  have hY_ne : Nonempty Y := ⟨⟨y 0, 0, rfl⟩⟩
  have hY_cnt : Countable Y := (Set.countable_range y).to_subtype
  have hpcbX : HasPointCountableBasis X := hasPointCountableBasis_iff.mpr ⟨ℬ, hℬ_basis, hℬ_cnt⟩
  have hpcbY : HasPointCountableBasis Y := hpcbX.subtype Y
  have hscY : SecondCountableTopology Y :=
    secondCountableTopology_of_hasPointCountableBasis_of_countable hpcbY
  have hmetY : MetrizableSpace Y := TopologicalSpace.metrizableSpace_of_t3_secondCountable Y
  have hpreY : Preperfect Y := by
    rw [preperfect_iff_nhds]
    rintro _ ⟨m, rfl⟩ V hV
    obtain ⟨W, hWV, hWo, hmW⟩ := mem_nhds_iff.mp hV
    obtain ⟨B, hBℬ, hmB, hBW⟩ := hℬ_basis.exists_subset_of_mem_open hmW hWo
    obtain ⟨k, hk⟩ := (hU (y m)).2 B hBℬ hmB
    let ρ : List ℕ := prefixEnum m
    let m' : ℕ := prefixEnum.symm (ρ ++ [k])
    have hp : ρ <+: ρ ++ [k] := ⟨[k], rfl⟩
    have hne : ρ ≠ ρ ++ [k] := by
      intro h
      have := congrArg List.length h
      simp at this
    have hmm' : m < m' := by
      simpa only [ρ, m', Equiv.symm_apply_apply] using prefixEnum_symm_lt_of_isPrefix_ne hp hne
    have hconv := (seq m').conv ρ ⟨m, Set.mem_Iic.mpr hmm'.le, rfl⟩ k
      ⟨m', Set.mem_Iic.mpr le_rfl, Equiv.apply_symm_apply _ _⟩
    have hm_symm : prefixEnum.symm ρ = m := prefixEnum.symm_apply_apply m
    have hm'_symm : prefixEnum.symm (ρ ++ [k]) = m' := rfl
    rw [hm_symm, hm'_symm, hseq_le hmm'.le, hseq_le le_rfl] at hconv
    have hym'V : y m' ∈ V := hWV (hBW (hk ▸ hconv))
    exact ⟨y m', ⟨hym'V, m', rfl⟩, hy_inj.ne hmm'.ne'⟩
  have hperfY : PerfectSpace Y := TopologicalSpace.preperfect_iff_perfectSpace_subtype.mp hpreY
  obtain ⟨e⟩ := TopologicalSpace.nonempty_homeomorph_rat_of_countable_metrizable Y
  refine ⟨Y, ⟨e⟩, fun a ha ↦ ?_⟩
  obtain ⟨x, ⟨m₁, rfl⟩, z, ⟨m₂, rfl⟩, hne, rfl⟩ := (mem_pairImage_iff c Y a).mp ha
  have hmne : m₁ ≠ m₂ := fun h ↦ hne (by rw [h])
  have hcolor : colorAt c (y m₁) (y m₂) i ∨ colorAt c (y m₁) (y m₂) j := by
    rcases lt_or_gt_of_ne hmne with hlt | hgt
    · have hram := (seq m₂).ramsey m₁ hlt.le m₂ le_rfl hlt
      rw [hseq_le hlt.le] at hram
      have hnot : ¬ prefixEnum m₂ <+: prefixEnum m₁ := not_isPrefix_of_lt hlt
      rcases trichotomy_of_not_isPrefix hnot with hp | hlex | hlex
      · exact Or.inl (hram.1 hp)
      · exact Or.inr (hram.2.1 hlex)
      · exact Or.inl (hram.2.2 hlex)
    · have hram := (seq m₁).ramsey m₂ hgt.le m₁ le_rfl hgt
      rw [hseq_le hgt.le] at hram
      have hnot : ¬ prefixEnum m₁ <+: prefixEnum m₂ := not_isPrefix_of_lt hgt
      rcases trichotomy_of_not_isPrefix hnot with hp | hlex | hlex
      · exact Or.inl (colorAt_symm (hram.1 hp))
      · exact Or.inr (colorAt_symm (hram.2.1 hlex))
      · exact Or.inl (colorAt_symm (hram.2.2 hlex))
  have hcol_a : colorAt c (y m₁) (y m₂) (c ⟨s(y m₁, y m₂), Sym2.mk_isDiag_iff.not.mpr hne⟩) :=
    (colorAt_of_ne hne).mpr rfl
  rcases hcolor with hi | hj
  · exact Or.inl (colorAt_unique hcol_a hi)
  · exact Or.inr (colorAt_unique hcol_a hj)

/-- **Raghavan–Todorčević construction**: if `(A, I)` is a winning pair for a pair coloring `c`
on a `T₃` space `X` with a point-countable basis `ℬ` enumerated locally by `U`, then there exists
a subset `Y ⊆ X` homeomorphic to `ℚ` on which `c` takes at most two colors. -/
theorem exists_homeomorph_rat_encard_le_two_of_isWinningPair
    {X : Type*} [TopologicalSpace X] [T3Space X]
    {ℬ : Set (Set X)} (hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ)
    (hℬ_cnt : ∀ x : X, {V ∈ ℬ | x ∈ V}.Countable)
    {H : Type*} {I : Order.Ideal (Set (Set.CountableSubset H))}
    (hI : Set.CountableSubset.IsFineNormalIdeal I)
    {F : Set.CountableSubset H → X} {K : ℕ}
    {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X}
    (hU : ∀ x : X, (∀ k, U x k ∈ ℬ ∧ x ∈ U x k) ∧ (∀ V ∈ ℬ, x ∈ V → ∃ k, U x k = V))
    {A : Set (Set.CountableSubset H)} (hA : A ∉ I)
    (hwin : IsWinningPair I F c U A) :
    ∃ Y : Set X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 := by
  obtain ⟨i, j, hij⟩ := isWinningPair_iff.mp hwin
  obtain ⟨Y, hY, hsub⟩ :=
    exists_homeomorph_rat_pairImage_subset_of_isWinningPairFor
      hℬ_basis hℬ_cnt hI hU hA hij
  refine ⟨Y, hY, ?_⟩
  calc
    (pairImage c Y).encard ≤ ({i, j} : Set (Fin K)).encard := Set.encard_mono hsub
    _ ≤ ({j} : Set (Fin K)).encard + 1 := Set.encard_insert_le _ _
    _ = 2 := by
      rw [Set.encard_singleton]
      norm_num

end RaghavanTodorcevicTheorem

end Papers.arxiv_2405_18431

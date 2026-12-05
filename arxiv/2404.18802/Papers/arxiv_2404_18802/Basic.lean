module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Endhered patterns in perfect matchings: basic definitions

This module defines endhered (end-adhered) patterns in perfect matchings on `Fin (2 * n)`,
following Section 2.1 and the beginning of Section 2.2 of Biane, Hampikian, Kirgizov, and
Nurligareev (`arXiv:2404.18802`).

A perfect matching of size `n` is modeled canonically as `TauCeti.PerfectMatching (Fin (2 * n))`,
i.e. a fixed-point-free involution on `{0, ..., 2n - 1}`. An endhered pattern of size `p` is a
permutational matching whose starting points precede all ending points; these correspond
bijectively to permutations `π : Equiv.Perm (Fin p)` via `ofPerm`.

## Main declarations

* `Papers.arxiv_2404_18802.card_perfectMatching_fin_two_mul`: there are `(2 * n - 1)‼`
  perfect matchings of size `n`.
* `Papers.arxiv_2404_18802.isStart`, `Papers.arxiv_2404_18802.isEnd`: starting and
  ending points of arcs in a perfect matching.
* `Papers.arxiv_2404_18802.IsEndheredPattern`, `Papers.arxiv_2404_18802.ofPerm`,
  `Papers.arxiv_2404_18802.endheredPatternEquiv`: permutational matchings and their bijection
  with `Equiv.Perm (Fin p)`.
* `Papers.arxiv_2404_18802.patternId`, `Papers.arxiv_2404_18802.patternRev`,
  `Papers.arxiv_2404_18802.pattern12`, `Papers.arxiv_2404_18802.pattern21`, and the
  six size-3 patterns `pattern123`, `pattern321`, `pattern132`, `pattern213`, `pattern231`,
  `pattern312`.
* `Papers.arxiv_2404_18802.HasOccurrence`, `Papers.arxiv_2404_18802.occurrenceFinset`,
  `Papers.arxiv_2404_18802.occurrenceCount`, `Papers.arxiv_2404_18802.patternDist`,
  `Papers.arxiv_2404_18802.jointPatternDist`, `Papers.arxiv_2404_18802.WilfEquiv`:
  pattern occurrences, occurrence counts, univariate and bivariate distributions, and Wilf
  equivalence.
* `Papers.arxiv_2404_18802.HasOccurrenceLiteral`,
  `Papers.arxiv_2404_18802.not_hasOccurrenceLiteral_ofPerm_pattern21`: witness for the
  upper-bound typo (`j ≤ n - p` instead of `j ≤ 2n - p`) in Definition 2.1.

## Source correspondence

* Section 2.1, matching cardinality `(2n - 1)‼`
* Definition 2.1, endhered patterns and occurrences
* Section 2.2, notation `a_{n,k}(\pi)`, `a_{n,k,m}(\pi, \tau)`, and
  Wilf equivalence

## Formalization Notes

* Definition 2.1 writes `i + p ≤ j ≤ n - p` for the occurrence index
  range in a size-`n` matching on `2n` points; the upper bound should be `j ≤ 2n - p` (so that
  the ending points `j + 1, ..., j + p` lie in `{1, ..., 2n}`). Under the literal bound
  `j ≤ n - p`, `ofPerm pattern21` (size `n = 2`) has zero occurrences of `pattern21`
  (`not_hasOccurrenceLiteral_ofPerm_pattern21`), contradicting `a_{2,1}(21) = 1`.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section Matchings

/-- There are `(2 * n - 1)‼` perfect matchings of size `n` on `Fin (2 * n)`. -/
theorem card_perfectMatching_fin_two_mul (n : ℕ) :
    Fintype.card (TauCeti.PerfectMatching (Fin (2 * n))) = (2 * n - 1)‼ :=
  TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))

/-- A point `x` is a starting (left) endpoint of an arc in `μ` if `x < μ x`. -/
def isStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) : Prop :=
  x < μ.val x

/-- A point `x` is an ending (right) endpoint of an arc in `μ` if `μ x < x`. -/
def isEnd {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) : Prop :=
  μ.val x < x

/-- Defining equivalence for `isStart`. -/
@[simp, grind =]
theorem isStart_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    isStart μ x ↔ x < μ.val x := by rfl

/-- Defining equivalence for `isEnd`. -/
@[simp, grind =]
theorem isEnd_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n)) :
    isEnd μ x ↔ μ.val x < x := by rfl

/-- Decidability of `isStart`. -/
instance instDecidableIsStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : Decidable (isStart μ x) :=
  decidable_of_iff (x < μ.val x) (isStart_iff μ x).symm

/-- Decidability of `isEnd`. -/
instance instDecidableIsEnd {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : Decidable (isEnd μ x) :=
  decidable_of_iff (μ.val x < x) (isEnd_iff μ x).symm

/-- Every point of a perfect matching is either a starting point or an ending point, exclusively. -/
theorem isStart_iff_not_isEnd {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isStart μ x ↔ ¬ isEnd μ x := by
  simp only [isStart_iff, isEnd_iff, not_lt]
  exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (μ.apply_ne x).symm⟩

/-- Every point of a perfect matching is an ending point iff it is not a starting point. -/
theorem isEnd_iff_not_isStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isEnd μ x ↔ ¬ isStart μ x := by
  rw [isStart_iff_not_isEnd, not_not]

/-- The partner of a starting point is an ending point. -/
theorem isEnd_apply_iff_isStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isEnd μ (μ.val x) ↔ isStart μ x := by
  simp [isEnd_iff, isStart_iff]

/-- The partner of an ending point is a starting point. -/
theorem isStart_apply_iff_isEnd {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (x : Fin (2 * n)) : isStart μ (μ.val x) ↔ isEnd μ x := by
  simp [isEnd_iff, isStart_iff]

/-- A perfect matching of size `n` has exactly `n` starting points. -/
theorem card_filter_isStart {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (Finset.univ.filter fun x ↦ isStart μ x).card = n := by
  have hbij : (Finset.univ.filter fun x ↦ isStart μ x).card =
      (Finset.univ.filter fun x ↦ isEnd μ x).card := by
    refine Finset.card_bij (fun x _ ↦ μ.val x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (isEnd_apply_iff_isStart μ x).mpr hx
    · intro x _ y _ hxy
      exact μ.val.injective hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨μ.val y, ?_, μ.apply_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isStart_apply_iff_isEnd μ y).mpr hy
  have hdisj : Disjoint (Finset.univ.filter fun x ↦ isStart μ x)
      (Finset.univ.filter fun x ↦ isEnd μ x) := by
    rw [Finset.disjoint_filter]
    intro x _ hs he
    exact ((isStart_iff_not_isEnd μ x).mp hs) he
  have hunion : (Finset.univ.filter fun x ↦ isStart μ x) ∪
      (Finset.univ.filter fun x ↦ isEnd μ x) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [isEnd_iff_not_isStart]
    exact em (isStart μ x)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, ← hbij] at hcard
  omega

/-- A perfect matching of size `n` has exactly `n` ending points. -/
theorem card_filter_isEnd {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (Finset.univ.filter fun x ↦ isEnd μ x).card = n := by
  have hcompl : (Finset.univ.filter fun x ↦ isEnd μ x) =
      (Finset.univ.filter fun x ↦ ¬ isStart μ x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isEnd_iff_not_isStart μ x
  rw [hcompl, Finset.filter_not, Finset.card_sdiff]
  have hsub : (Finset.univ.filter fun x ↦ isStart μ x) ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin, card_filter_isStart]
  omega

private theorem card_filter_lt_fin {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.1 < k).card = k := by
  refine (Finset.card_bij (t := Finset.range k) (fun (x : Fin N) _ ↦ x.1) ?_ ?_ ?_).trans
    (Finset.card_range k)
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩

private theorem card_filter_ge_fin {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ k ≤ x.1).card = N - k := by
  have h1 : (Finset.univ.filter fun x : Fin N ↦ k ≤ x.1) =
      (Finset.univ.filter fun x : Fin N ↦ ¬ x.1 < k) := by
    ext x; simp
  rw [h1, Finset.filter_not, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_filter_lt_fin hk]

end Matchings

section EndheredPatterns

/-- A perfect matching of size `p` is an *endhered pattern* (permutational matching) if every
point in the left half `{0, ..., p - 1}` is matched to a point in the right half
`{p, ..., 2p - 1}`. -/
def IsEndheredPattern {p : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * p))) : Prop :=
  ∀ s : Fin p, p ≤ (σ.val ⟨s.1, by omega⟩).1

/-- Defining equivalence for `IsEndheredPattern`. -/
theorem isEndheredPattern_iff {p : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * p))) :
    IsEndheredPattern σ ↔ ∀ s : Fin p, p ≤ (σ.val ⟨s.1, by omega⟩).1 := by rfl

/-- Decidability of `IsEndheredPattern`. -/
instance instDecidableIsEndheredPattern {p : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * p))) :
    Decidable (IsEndheredPattern σ) :=
  decidable_of_iff (∀ s : Fin p, p ≤ (σ.val ⟨s.1, by omega⟩).1) (isEndheredPattern_iff σ).symm

/-- In an endhered pattern of size `p`, every right-half vertex is matched to a left-half
vertex. -/
theorem IsEndheredPattern.val_right_lt {p : ℕ} {σ : TauCeti.PerfectMatching (Fin (2 * p))}
    (hσ : IsEndheredPattern σ) (r : Fin p) :
    (σ.val ⟨p + r.1, by omega⟩).1 < p := by
  have hsub : Finset.image σ.val (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 < p) ⊆
      Finset.univ.filter fun x : Fin (2 * p) ↦ p ≤ x.1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hσ ⟨x.1, hx⟩
  have hcardL : (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 < p).card = p :=
    card_filter_lt_fin (by omega)
  have hcardR : (Finset.univ.filter fun x : Fin (2 * p) ↦ p ≤ x.1).card = p := by
    simpa [Nat.two_mul] using card_filter_ge_fin (N := 2 * p) (k := p) (by omega)
  have hsurj : Finset.image σ.val (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 < p) =
      Finset.univ.filter fun x : Fin (2 * p) ↦ p ≤ x.1 :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ σ.val.injective, hcardL, hcardR])
  have hmem : (⟨p + r.1, by omega⟩ : Fin (2 * p)) ∈
      Finset.image σ.val (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 < p) := by
    rw [hsurj]
    simp
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
  have hxlt : x.1 < p := (Finset.mem_filter.mp hx).2
  have := congrArg σ.val hxe
  rw [σ.apply_apply] at this
  rw [← this]
  exact hxlt

/-- A matching of size `p` is an endhered pattern iff the starting point of every arc precedes
the ending point of every arc. -/
theorem isEndheredPattern_iff_forall_lt {p : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * p))) :
    IsEndheredPattern σ ↔
      ∀ x y : Fin (2 * p), isStart σ x → isEnd σ y → x < y := by
  constructor
  · intro hσ x y hx hy
    have hxlt : x.1 < p := by
      by_contra hxge
      push Not at hxge
      have hr := hσ.val_right_lt ⟨x.1 - p, by omega⟩
      have hxeq : (⟨p + (x.1 - p), by omega⟩ : Fin (2 * p)) = x := Fin.ext (by dsimp; omega)
      rw [hxeq] at hr
      rw [isStart_iff, Fin.lt_def] at hx
      omega
    have hyle : p ≤ y.1 := by
      by_contra hylt
      push Not at hylt
      have hge := hσ ⟨y.1, hylt⟩
      have hyeq : (⟨y.1, by omega⟩ : Fin (2 * p)) = y := Fin.ext rfl
      rw [hyeq] at hge
      rw [isEnd_iff, Fin.lt_def] at hy
      omega
    exact Fin.lt_def.mpr (by omega)
  · intro h s
    have hcard_bound : ∀ y : Fin (2 * p), isEnd σ y → p ≤ y.1 := by
      intro y hy
      by_contra hylt
      push Not at hylt
      have hsub : (Finset.univ.filter fun x ↦ isStart σ x) ⊆
          (Finset.univ.filter fun x : Fin (2 * p) ↦ x.1 < y.1) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact Fin.lt_def.mp (h x y hx hy)
      have hle := Finset.card_le_card hsub
      rw [card_filter_isStart, card_filter_lt_fin (by omega)] at hle
      omega
    have hsStart : isStart σ ⟨s.1, by omega⟩ := by
      by_contra hnot
      have hge := hcard_bound ⟨s.1, by omega⟩ ((isEnd_iff_not_isStart σ _).mpr hnot)
      dsimp at hge
      omega
    exact hcard_bound (σ.val ⟨s.1, by omega⟩) ((isEnd_apply_iff_isStart σ _).mpr hsStart)

private def ofPermFun {p : ℕ} (π : Equiv.Perm (Fin p)) (x : Fin (2 * p)) : Fin (2 * p) :=
  if h : x.1 < p then ⟨p + (π⁻¹ ⟨x.1, h⟩).1, by omega⟩
  else ⟨(π ⟨x.1 - p, by omega⟩).1, by omega⟩

private theorem ofPermFun_left {p : ℕ} (π : Equiv.Perm (Fin p)) (s : Fin p) :
    ofPermFun π ⟨s.1, by omega⟩ = ⟨p + (π⁻¹ s).1, by omega⟩ := by
  simp [ofPermFun, s.2]

private theorem ofPermFun_right {p : ℕ} (π : Equiv.Perm (Fin p)) (r : Fin p) :
    ofPermFun π ⟨p + r.1, by omega⟩ = ⟨(π r).1, by omega⟩ := by
  have hnot : ¬ (p + r.1 < p) := by omega
  apply Fin.ext
  simp only [ofPermFun, hnot, ↓reduceDIte]
  have heq : (⟨p + r.1 - p, by omega⟩ : Fin p) = r := Fin.ext (by dsimp; omega)
  rw [heq]

private theorem ofPermFun_involutive {p : ℕ} (π : Equiv.Perm (Fin p)) :
    Function.Involutive (ofPermFun π) := fun x ↦ by
  by_cases h : x.1 < p
  · have hx : x = ⟨(⟨x.1, h⟩ : Fin p).1, by omega⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [ofPermFun_left, ofPermFun_right]
    apply Fin.ext
    have h1 : (π (π⁻¹ ⟨x.1, h⟩)).1 = x.1 :=
      congrArg Fin.val (π.apply_symm_apply ⟨x.1, h⟩)
    exact h1
  · have hx : x = ⟨p + (⟨x.1 - p, by omega⟩ : Fin p).1, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hx]
    rw [ofPermFun_right, ofPermFun_left]
    apply Fin.ext
    have h1 : (π⁻¹ (π ⟨x.1 - p, by omega⟩)).1 = x.1 - p :=
      congrArg Fin.val (π.symm_apply_apply ⟨x.1 - p, by omega⟩)
    change p + (π⁻¹ (π ⟨x.1 - p, by omega⟩)).1 = x.1
    omega

private theorem ofPermFun_ne {p : ℕ} (π : Equiv.Perm (Fin p)) (x : Fin (2 * p)) :
    ofPermFun π x ≠ x := by
  by_cases h : x.1 < p
  · have hx : x = ⟨(⟨x.1, h⟩ : Fin p).1, by omega⟩ := Fin.ext rfl
    rw [hx, ofPermFun_left]
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  · have hx : x = ⟨p + (⟨x.1 - p, by omega⟩ : Fin p).1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx, ofPermFun_right]
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    have hlt := (π ⟨x.1 - p, by omega⟩).2
    omega

/-- The permutational matching associated to a permutation `π : Equiv.Perm (Fin p)`:
each left vertex `s < p` is matched to `p + π⁻¹ s`, and each right vertex `p + r` is matched
to `π r`. -/
def ofPerm {p : ℕ} (π : Equiv.Perm (Fin p)) : TauCeti.PerfectMatching (Fin (2 * p)) :=
  TauCeti.PerfectMatching.ofInvolutive (ofPermFun_involutive π) (ofPermFun_ne π)

/-- Evaluation of `ofPerm π` on a left-half vertex `s < p`. -/
@[simp]
theorem ofPerm_val_left {p : ℕ} (π : Equiv.Perm (Fin p)) (s : Fin p) :
    ((ofPerm π).val ⟨s.1, by omega⟩).1 = p + (π⁻¹ s).1 := by
  rw [ofPerm, TauCeti.PerfectMatching.ofInvolutive_apply, ofPermFun_left]

/-- Evaluation of `ofPerm π` on a right-half vertex `p + r`. -/
@[simp]
theorem ofPerm_val_right {p : ℕ} (π : Equiv.Perm (Fin p)) (r : Fin p) :
    ((ofPerm π).val ⟨p + r.1, by omega⟩).1 = (π r).1 := by
  rw [ofPerm, TauCeti.PerfectMatching.ofInvolutive_apply, ofPermFun_right]

/-- Every matching produced by `ofPerm` is an endhered pattern. -/
theorem isEndheredPattern_ofPerm {p : ℕ} (π : Equiv.Perm (Fin p)) :
    IsEndheredPattern (ofPerm π) := by
  intro s
  rw [ofPerm_val_left]
  omega

/-- The permutation extracted from an endhered pattern `σ` of size `p`: `r ↦ σ(p + r)`. -/
def toPerm {p : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * p))) (hσ : IsEndheredPattern σ) :
    Equiv.Perm (Fin p) where
  toFun r := ⟨(σ.val ⟨p + r.1, by omega⟩).1, hσ.val_right_lt r⟩
  invFun s := ⟨(σ.val ⟨s.1, by omega⟩).1 - p, by have := hσ s; omega⟩
  left_inv r := by
    apply Fin.ext
    dsimp
    rw [σ.apply_apply]
    dsimp
    omega
  right_inv s := by
    apply Fin.ext
    dsimp
    have hge := hσ s
    have hfin : (⟨p + ((σ.val ⟨s.1, by omega⟩).1 - p), by omega⟩ : Fin (2 * p)) =
        σ.val ⟨s.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, σ.apply_apply]

/-- Evaluation of `toPerm`. -/
@[simp]
theorem toPerm_apply {p : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * p)))
    (hσ : IsEndheredPattern σ) (r : Fin p) :
    (toPerm σ hσ r).1 = (σ.val ⟨p + r.1, by omega⟩).1 := by
  rfl

/-- Bijection between permutations of `Fin p` and endhered patterns (permutational matchings)
of size `p`. -/
def endheredPatternEquiv (p : ℕ) :
    Equiv.Perm (Fin p) ≃ {σ : TauCeti.PerfectMatching (Fin (2 * p)) // IsEndheredPattern σ} where
  toFun π := ⟨ofPerm π, isEndheredPattern_ofPerm π⟩
  invFun σ := toPerm σ.1 σ.2
  left_inv π := by
    ext r
    simp [toPerm_apply, ofPerm_val_right]
  right_inv σ := by
    apply Subtype.ext
    dsimp
    refine TauCeti.PerfectMatching.ext_of_eqOn
      (s := {x : Fin (2 * p) | p ≤ x.1}) ?_ ?_
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
      exact isEndheredPattern_ofPerm (toPerm σ.1 σ.2) ⟨x.1, hx⟩
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      apply Fin.ext
      let r : Fin p := ⟨x.1 - p, by omega⟩
      have hxeq : x = ⟨p + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      conv_lhs => rw [hxeq]
      have h1 := ofPerm_val_right (toPerm σ.1 σ.2) r
      rw [h1, toPerm_apply]
      rw [← hxeq]

/-- Forward application of `endheredPatternEquiv`. -/
@[simp]
theorem endheredPatternEquiv_apply_val {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (endheredPatternEquiv p π).1 = ofPerm π := by rfl

/-- Evaluation of the inverse of `endheredPatternEquiv`. -/
@[simp]
theorem endheredPatternEquiv_symm_apply {p : ℕ}
    (σ : {σ : TauCeti.PerfectMatching (Fin (2 * p)) // IsEndheredPattern σ}) (r : Fin p) :
    ((endheredPatternEquiv p).symm σ r).1 = (σ.1.val ⟨p + r.1, by omega⟩).1 := by rfl

end EndheredPatterns

section CanonicalPatterns

/-- The identity endhered pattern `1 2 ... p` of size `p`. -/
def patternId (p : ℕ) : Equiv.Perm (Fin p) := 1

/-- The reversing endhered pattern `p ... 2 1` of size `p`. -/
def patternRev (p : ℕ) : Equiv.Perm (Fin p) := Fin.revPerm

/-- The size-2 crossing pattern `12`. -/
def pattern12 : Equiv.Perm (Fin 2) := 1

/-- The size-2 nested pattern `21`. -/
def pattern21 : Equiv.Perm (Fin 2) := Fin.revPerm

/-- The size-3 pattern `123`. -/
def pattern123 : Equiv.Perm (Fin 3) := 1

/-- The size-3 pattern `321`. -/
def pattern321 : Equiv.Perm (Fin 3) := Fin.revPerm

/-- The size-3 pattern `132` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`). -/
def pattern132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The size-3 pattern `213` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2`). -/
def pattern213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The size-3 pattern `231` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def pattern231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The size-3 pattern `312` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def pattern312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

@[simp] theorem patternId_apply {p : ℕ} (x : Fin p) : patternId p x = x := by rfl
@[simp] theorem patternId_inv (p : ℕ) : (patternId p)⁻¹ = patternId p := by rfl
@[simp] theorem patternRev_apply {p : ℕ} (x : Fin p) : patternRev p x = x.rev := by rfl
@[simp] theorem patternRev_inv (p : ℕ) : (patternRev p)⁻¹ = patternRev p := by
  ext x; simp [patternRev]

@[simp] theorem pattern12_inv : pattern12⁻¹ = pattern12 := by rfl
@[simp] theorem pattern12_zero : pattern12 0 = 0 := by rfl
@[simp] theorem pattern12_one : pattern12 1 = 1 := by rfl

@[simp] theorem pattern21_inv : pattern21⁻¹ = pattern21 := by ext x; fin_cases x <;> rfl
@[simp] theorem pattern21_zero : pattern21 0 = 1 := by rfl
@[simp] theorem pattern21_one : pattern21 1 = 0 := by rfl

@[simp] theorem pattern123_inv : pattern123⁻¹ = pattern123 := by rfl
@[simp] theorem pattern123_zero : pattern123 0 = 0 := by rfl
@[simp] theorem pattern123_one : pattern123 1 = 1 := by rfl
@[simp] theorem pattern123_two : pattern123 2 = 2 := by rfl

@[simp] theorem pattern321_inv : pattern321⁻¹ = pattern321 := by ext x; fin_cases x <;> rfl
@[simp] theorem pattern321_zero : pattern321 0 = 2 := by rfl
@[simp] theorem pattern321_one : pattern321 1 = 1 := by rfl
@[simp] theorem pattern321_two : pattern321 2 = 0 := by rfl

@[simp] theorem pattern132_inv : pattern132⁻¹ = pattern132 := by
  simp [pattern132]
@[simp] theorem pattern132_zero : pattern132 0 = 0 := by decide
@[simp] theorem pattern132_one : pattern132 1 = 2 := by decide
@[simp] theorem pattern132_two : pattern132 2 = 1 := by decide

@[simp] theorem pattern213_inv : pattern213⁻¹ = pattern213 := by
  simp [pattern213]
@[simp] theorem pattern213_zero : pattern213 0 = 1 := by decide
@[simp] theorem pattern213_one : pattern213 1 = 0 := by decide
@[simp] theorem pattern213_two : pattern213 2 = 2 := by decide

@[simp] theorem pattern231_zero : pattern231 0 = 1 := by decide
@[simp] theorem pattern231_one : pattern231 1 = 2 := by decide
@[simp] theorem pattern231_two : pattern231 2 = 0 := by decide

@[simp] theorem pattern312_zero : pattern312 0 = 2 := by decide
@[simp] theorem pattern312_one : pattern312 1 = 0 := by decide
@[simp] theorem pattern312_two : pattern312 2 = 1 := by decide

@[simp] theorem pattern231_inv : pattern231⁻¹ = pattern312 := by
  ext x; fin_cases x <;> decide

@[simp] theorem pattern312_inv : pattern312⁻¹ = pattern231 := by
  ext x; fin_cases x <;> decide

end CanonicalPatterns

section Occurrences

/-- A matching `μ` of size `n` contains an endhered pattern `π` of size `p` at 0-indexed position
`(i, j)` (corresponding to 1-indexed `(i + 1, j + 1)`) if `i + p ≤ j`, `j + p ≤ 2 * n`, and
`μ(i + s) = j + π⁻¹(s)` for all `s : Fin p`. -/
def HasOccurrence {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (i j : ℕ) : Prop :=
  ∃ hij : i + p ≤ j, ∃ hjn : j + p ≤ 2 * n,
    ∀ s : Fin p, (μ.val ⟨i + s.1, by omega⟩).1 = j + (π⁻¹ s).1

/-- Defining equivalence for `HasOccurrence`. -/
theorem hasOccurrence_def {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (i j : ℕ) :
    HasOccurrence μ π i j ↔
      ∃ hij : i + p ≤ j, ∃ hjn : j + p ≤ 2 * n,
        ∀ s : Fin p, (μ.val ⟨i + s.1, by omega⟩).1 = j + (π⁻¹ s).1 := by rfl

/-- Decidability of `HasOccurrence`. -/
instance instDecidableHasOccurrence {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (i j : ℕ) : Decidable (HasOccurrence μ π i j) :=
  decidable_of_iff
    (∃ hij : i + p ≤ j, ∃ hjn : j + p ≤ 2 * n,
      ∀ s : Fin p, (μ.val ⟨i + s.1, by omega⟩).1 = j + (π⁻¹ s).1)
    (hasOccurrence_def μ π i j).symm

/-- Right-endpoint characterization of `HasOccurrence`: `μ` contains `π` at `(i, j)` iff
`i + p ≤ j`, `j + p ≤ 2 * n`, and `μ(j + r) = i + π(r)` for all `r : Fin p`. -/
theorem hasOccurrence_iff_right {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (i j : ℕ) :
    HasOccurrence μ π i j ↔
      i + p ≤ j ∧ ∃ hjn : j + p ≤ 2 * n,
        ∀ r : Fin p, (μ.val ⟨j + r.1, by omega⟩).1 = i + (π r).1 := by
  rw [hasOccurrence_def]
  refine ⟨fun ⟨hij, hjn, h⟩ ↦ ⟨hij, hjn, fun r ↦ ?_⟩,
    fun ⟨hij, hjn, h⟩ ↦ ⟨hij, hjn, fun s ↦ ?_⟩⟩
  · have h1 := h (π r)
    have hinv : π⁻¹ (π r) = r := π.symm_apply_apply r
    rw [hinv] at h1
    have hfin : μ.val ⟨i + (π r).1, by omega⟩ = ⟨j + r.1, by omega⟩ := Fin.ext h1
    have h2 := μ.apply_eq_of_apply_eq hfin
    exact congrArg Fin.val h2
  · have h1 := h (π⁻¹ s)
    have hinv : π (π⁻¹ s) = s := π.apply_symm_apply s
    rw [hinv] at h1
    have hfin : μ.val ⟨j + (π⁻¹ s).1, by omega⟩ = ⟨i + s.1, by omega⟩ := Fin.ext h1
    have h2 := μ.apply_eq_of_apply_eq hfin
    exact congrArg Fin.val h2

/-- The left index plus pattern size does not exceed the right index in an occurrence. -/
theorem HasOccurrence.left_add_le {n p : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {π : Equiv.Perm (Fin p)} {i j : ℕ} (h : HasOccurrence μ π i j) : i + p ≤ j :=
  ((hasOccurrence_def μ π i j).mp h).1

/-- The right index plus pattern size does not exceed `2 * n` in an occurrence. -/
theorem HasOccurrence.right_add_le {n p : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {π : Equiv.Perm (Fin p)} {i j : ℕ} (h : HasOccurrence μ π i j) : j + p ≤ 2 * n :=
  ((hasOccurrence_def μ π i j).mp h).2.1

/-- Every left position of an occurrence is a starting point of `μ`. -/
theorem HasOccurrence.isStart {n p : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {π : Equiv.Perm (Fin p)} {i j : ℕ} (h : HasOccurrence μ π i j) (s : Fin p) :
    isStart μ ⟨i + s.1, by have := h.left_add_le; have := h.right_add_le; omega⟩ := by
  rcases (hasOccurrence_def μ π i j).mp h with ⟨hij, hjn, hm⟩
  rw [isStart_iff, Fin.lt_def, hm s]
  dsimp
  omega

/-- Every right position of an occurrence is an ending point of `μ`. -/
theorem HasOccurrence.isEnd {n p : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {π : Equiv.Perm (Fin p)} {i j : ℕ} (h : HasOccurrence μ π i j) (r : Fin p) :
    isEnd μ ⟨j + r.1, by have := h.right_add_le; omega⟩ := by
  rcases (hasOccurrence_iff_right μ π i j).mp h with ⟨hij, hjn, hm⟩
  rw [isEnd_iff, Fin.lt_def, hm r]
  dsimp
  omega

/-- For a nonempty pattern `π` (`0 < p`), the left index `i` uniquely determines `j`. -/
theorem HasOccurrence.unique_right {n p : ℕ} (hp : 0 < p)
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {π : Equiv.Perm (Fin p)} {i j₁ j₂ : ℕ}
    (h₁ : HasOccurrence μ π i j₁) (h₂ : HasOccurrence μ π i j₂) : j₁ = j₂ := by
  rcases (hasOccurrence_def μ π i j₁).mp h₁ with ⟨hij₁, hjn₁, hm₁⟩
  rcases (hasOccurrence_def μ π i j₂).mp h₂ with ⟨hij₂, hjn₂, hm₂⟩
  let s₀ : Fin p := ⟨0, hp⟩
  have e₁ := hm₁ s₀
  have e₂ := hm₂ s₀
  have hfin : (⟨i + s₀.1, by omega⟩ : Fin (2 * n)) = ⟨i + s₀.1, by omega⟩ := rfl
  rw [hfin] at e₁
  omega

/-- For a nonempty pattern `π` (`0 < p`), the right index `j` uniquely determines `i`. -/
theorem HasOccurrence.unique_left {n p : ℕ} (hp : 0 < p)
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {π : Equiv.Perm (Fin p)} {i₁ i₂ j : ℕ}
    (h₁ : HasOccurrence μ π i₁ j) (h₂ : HasOccurrence μ π i₂ j) : i₁ = i₂ := by
  rcases (hasOccurrence_iff_right μ π i₁ j).mp h₁ with ⟨hij₁, hjn₁, hm₁⟩
  rcases (hasOccurrence_iff_right μ π i₂ j).mp h₂ with ⟨hij₂, hjn₂, hm₂⟩
  let r₀ : Fin p := ⟨0, hp⟩
  have e₁ := hm₁ r₀
  have e₂ := hm₂ r₀
  have hfin : (⟨j + r₀.1, by omega⟩ : Fin (2 * n)) = ⟨j + r₀.1, by omega⟩ := rfl
  rw [hfin] at e₁
  omega

/-- Every permutational matching `ofPerm π` contains `π` at position `(0, p)`. -/
theorem hasOccurrence_ofPerm_self {p : ℕ} (π : Equiv.Perm (Fin p)) :
    HasOccurrence (ofPerm π) π 0 p := by
  rw [hasOccurrence_def]
  refine ⟨by omega, by omega, fun s ↦ ?_⟩
  have hfin : (⟨0 + s.1, by omega⟩ : Fin (2 * p)) = ⟨s.1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfin, ofPerm_val_left]

/-- The finite set of occurrence positions `(i, j)` of an endhered pattern `π` in `μ`. -/
def occurrenceFinset {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter fun ij ↦ HasOccurrence μ π ij.1.1 ij.2.1

/-- Membership characterization for `occurrenceFinset`. -/
@[simp, grind =]
theorem mem_occurrenceFinset {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (ij : Fin (2 * n) × Fin (2 * n)) :
    ij ∈ occurrenceFinset μ π ↔ HasOccurrence μ π ij.1.1 ij.2.1 := by
  simp [occurrenceFinset]

/-- The number of occurrences of an endhered pattern `π` in a perfect matching `μ`. -/
def occurrenceCount {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) : ℕ :=
  (occurrenceFinset μ π).card

/-- Defining equation for `occurrenceCount`. -/
theorem occurrenceCount_def {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) :
    occurrenceCount μ π = (occurrenceFinset μ π).card := by rfl

/-- A matching has zero occurrences of `π` iff no valid position `(i, j)` holds an occurrence
(for `0 < p`, every occurrence position lies in `Fin (2 * n) × Fin (2 * n)`). -/
theorem occurrenceCount_eq_zero_iff {n p : ℕ} (hp : 0 < p)
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (π : Equiv.Perm (Fin p)) :
    occurrenceCount μ π = 0 ↔ ∀ i j, ¬ HasOccurrence μ π i j := by
  rw [occurrenceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i j hij
    have hi : i < 2 * n := by have := hij.left_add_le; have := hij.right_add_le; omega
    have hj : j < 2 * n := by have := hij.right_add_le; omega
    exact h (⟨i, hi⟩, ⟨j, hj⟩) ((mem_occurrenceFinset μ π _).mpr hij)
  · intro h ij hij
    exact h ij.1.1 ij.2.1 ((mem_occurrenceFinset μ π ij).mp hij)

/-- For a nonempty pattern `π` (`0 < p`), a matching of size `n` has at most `n` occurrences
of `π`. -/
theorem occurrenceCount_le {n p : ℕ} (hp : 0 < p)
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) (π : Equiv.Perm (Fin p)) :
    occurrenceCount μ π ≤ n := by
  rw [occurrenceCount_def]
  have hle : (occurrenceFinset μ π).card ≤ (Finset.univ.filter fun x ↦ isStart μ x).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ij hij
      have hocc : HasOccurrence μ π ij.1.1 ij.2.1 := (mem_occurrenceFinset μ π ij).mp hij
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have h0 := hocc.isStart ⟨0, hp⟩
      have hfin : (⟨ij.1.1 + 0, by have := hocc.left_add_le; have := hocc.right_add_le; omega⟩ :
          Fin (2 * n)) = ij.1 := Fin.ext (Nat.add_zero _)
      simpa [hfin] using h0
    · intro ij₁ h₁ ij₂ h₂ hfst
      have ho₁ : HasOccurrence μ π ij₁.1.1 ij₁.2.1 := (mem_occurrenceFinset μ π ij₁).mp h₁
      have ho₂ : HasOccurrence μ π ij₂.1.1 ij₂.2.1 := (mem_occurrenceFinset μ π ij₂).mp h₂
      have h1 : ij₁.1 = ij₂.1 := hfst
      have h2 : ij₁.2.1 = ij₂.2.1 := ho₁.unique_right hp (h1 ▸ ho₂)
      exact Prod.ext h1 (Fin.ext h2)
  exact le_trans hle (le_of_eq (card_filter_isStart μ))

/-- The number `a_{n,k}(π)` of perfect matchings of size `n` with exactly `k` occurrences of the
endhered pattern `π`. -/
def patternDist {p : ℕ} (π : Equiv.Perm (Fin p)) (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
    occurrenceCount μ π = k).card

/-- Defining equation for `patternDist`. -/
theorem patternDist_def {p : ℕ} (π : Equiv.Perm (Fin p)) (n k : ℕ) :
    patternDist π n k =
      (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
        occurrenceCount μ π = k).card := by rfl

/-- Summing `patternDist π n k` over `k ∈ {0, ..., n}` yields `(2 * n - 1)‼` whenever `0 < p`. -/
theorem sum_patternDist_eq_doubleFactorial {p : ℕ} (hp : 0 < p) (π : Equiv.Perm (Fin p)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), patternDist π n k = (2 * n - 1)‼ := by
  simp only [patternDist_def]
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.range (n + 1)).biUnion
        (fun k ↦ Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
          occurrenceCount μ π = k) = Finset.univ := by
      ext μ
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨occurrenceCount μ π, Nat.lt_succ_of_le (occurrenceCount_le hp μ π), rfl⟩
    rw [huniv, Finset.card_univ, card_perfectMatching_fin_two_mul]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro μ _ h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- The joint distribution `a_{n,k,m}(π, τ)`: the number of perfect matchings of size `n` with
`k` occurrences of `π` and `m` occurrences of `τ`. -/
def jointPatternDist {p : ℕ} (π τ : Equiv.Perm (Fin p)) (n k m : ℕ) : ℕ :=
  (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
    occurrenceCount μ π = k ∧ occurrenceCount μ τ = m).card

/-- Defining equation for `jointPatternDist`. -/
theorem jointPatternDist_def {p : ℕ} (π τ : Equiv.Perm (Fin p)) (n k m : ℕ) :
    jointPatternDist π τ n k m =
      (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
        occurrenceCount μ π = k ∧ occurrenceCount μ τ = m).card := by rfl

/-- Summing `jointPatternDist π τ n k m` over `m ∈ {0, ..., n}` recovers `patternDist π n k`
whenever `0 < p`. -/
theorem sum_jointPatternDist_right {p : ℕ} (hp : 0 < p) (π τ : Equiv.Perm (Fin p)) (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), jointPatternDist π τ n k m = patternDist π n k := by
  simp only [jointPatternDist_def, patternDist_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext μ
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hπ, _⟩; exact hπ
    · intro hπ
      exact ⟨occurrenceCount μ τ, Nat.lt_succ_of_le (occurrenceCount_le hp μ τ), hπ, rfl⟩
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro μ _ h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- Two endhered patterns `π` and `τ` are *Wilf equivalent* if they have the same number of
avoiding matchings for every positive size `n`. -/
def WilfEquiv {p : ℕ} (π τ : Equiv.Perm (Fin p)) : Prop :=
  ∀ n : ℕ, 0 < n → patternDist π n 0 = patternDist τ n 0

/-- Defining equivalence for `WilfEquiv`. -/
theorem wilfEquiv_def {p : ℕ} (π τ : Equiv.Perm (Fin p)) :
    WilfEquiv π τ ↔ ∀ n : ℕ, 0 < n → patternDist π n 0 = patternDist τ n 0 := by rfl

end Occurrences

section SpecificPatterns

/-- Explicit characterization of an occurrence of `pattern21` at `(i, j)`. -/
theorem hasOccurrence_pattern21_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i j : ℕ) :
    HasOccurrence μ pattern21 i j ↔
      i + 1 < j ∧ j + 1 < 2 * n ∧
        ∃ hi : i < 2 * n, ∃ hi1 : i + 1 < 2 * n,
          (μ.val ⟨i, hi⟩).1 = j + 1 ∧ (μ.val ⟨i + 1, hi1⟩).1 = j := by
  rw [hasOccurrence_def]
  constructor
  · rintro ⟨hij, hjn, h⟩
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · have h0 := h 0; simpa using h0
    · have h1 := h 1; simpa using h1
  · rintro ⟨hij, hjn, hi, hi1, h0, h1⟩
    refine ⟨by omega, by omega, fun s ↦ ?_⟩
    fin_cases s
    · simpa using h0
    · simpa using h1

/-- Predicate indicating that `i` is the leftmost starting point of a `pattern21` occurrence in
`μ`: both `i` and `i + 1` are starting points and `μ(i) = μ(i + 1) + 1`. -/
def isPattern21Start {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n))) (i : Fin (2 * n)) :
    Prop :=
  ∃ hi : i.1 + 1 < 2 * n,
    i.1 + 1 < (μ.val ⟨i.1 + 1, hi⟩).1 ∧ (μ.val i).1 = (μ.val ⟨i.1 + 1, hi⟩).1 + 1

/-- Defining equivalence for `isPattern21Start`. -/
theorem isPattern21Start_def {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) :
    isPattern21Start μ i ↔
      ∃ hi : i.1 + 1 < 2 * n,
        i.1 + 1 < (μ.val ⟨i.1 + 1, hi⟩).1 ∧ (μ.val i).1 = (μ.val ⟨i.1 + 1, hi⟩).1 + 1 := by rfl

/-- Decidability of `isPattern21Start`. -/
instance instDecidableIsPattern21Start {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) : Decidable (isPattern21Start μ i) :=
  decidable_of_iff
    (∃ hi : i.1 + 1 < 2 * n,
      i.1 + 1 < (μ.val ⟨i.1 + 1, hi⟩).1 ∧ (μ.val i).1 = (μ.val ⟨i.1 + 1, hi⟩).1 + 1)
    (isPattern21Start_def μ i).symm

/-- `i` satisfies `isPattern21Start μ i` iff `μ` has a `pattern21` occurrence starting at `i`. -/
theorem isPattern21Start_iff_exists {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i : Fin (2 * n)) :
    isPattern21Start μ i ↔ ∃ j : ℕ, HasOccurrence μ pattern21 i.1 j := by
  constructor
  · rintro ⟨hi, hlt, heq⟩
    refine ⟨(μ.val ⟨i.1 + 1, hi⟩).1, (hasOccurrence_pattern21_iff μ i.1 _).mpr ?_⟩
    refine ⟨hlt, by have := (μ.val i).2; omega, i.2, hi, heq, rfl⟩
  · rintro ⟨j, hj⟩
    rcases (hasOccurrence_pattern21_iff μ i.1 j).mp hj with ⟨hij, _, hi, hi1, h0, h1⟩
    have hfin : (⟨i.1, hi⟩ : Fin (2 * n)) = i := Fin.ext rfl
    rw [hfin] at h0
    exact ⟨hi1, by omega, by omega⟩

/-- The number of `pattern21` occurrences in `μ` equals the number of vertices `i` satisfying
`isPattern21Start μ i`. -/
theorem occurrenceCount_pattern21_eq_card_start {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount μ pattern21 = (Finset.univ.filter (isPattern21Start μ)).card := by
  rw [occurrenceCount_def]
  refine Finset.card_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isPattern21Start_iff_exists μ ij.1).mpr ⟨ij.2.1, (mem_occurrenceFinset μ _ ij).mp hij⟩
  · intro ij₁ h₁ ij₂ h₂ hfst
    have ho₁ := (mem_occurrenceFinset μ pattern21 ij₁).mp h₁
    have ho₂ := (mem_occurrenceFinset μ pattern21 ij₂).mp h₂
    have h2 : ij₁.2.1 = ij₂.2.1 := ho₁.unique_right (by omega) (hfst ▸ ho₂)
    exact Prod.ext hfst (Fin.ext h2)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases (isPattern21Start_iff_exists μ i).mp hi with ⟨j, hj⟩
    have hlt : j < 2 * n := by have := hj.right_add_le; omega
    exact ⟨(i, ⟨j, hlt⟩), (mem_occurrenceFinset μ pattern21 _).mpr hj, rfl⟩

/-- Any matching of size `n ≥ 1` has strictly fewer than `n` occurrences of `pattern21`. -/
theorem occurrenceCount_pattern21_lt {n : ℕ} (hn : 1 ≤ n)
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount μ pattern21 < n := by
  rw [occurrenceCount_pattern21_eq_card_start]
  have hlt : (Finset.univ.filter (isPattern21Start μ)).card <
      (Finset.univ.filter fun x ↦ isStart μ x).card := by
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨hi1, hlt, heq⟩
      rw [isStart_iff, Fin.lt_def]
      omega
    · have hne : (Finset.univ.filter fun x ↦ isStart μ x).Nonempty := by
        rw [← Finset.card_pos, card_filter_isStart]; omega
      let xmax := (Finset.univ.filter fun x ↦ isStart μ x).max' hne
      have hxmax_mem : xmax ∈ Finset.univ.filter fun x ↦ isStart μ x := Finset.max'_mem _ hne
      intro hsub
      have h21 : isPattern21Start μ xmax := (Finset.mem_filter.mp (hsub hxmax_mem)).2
      rcases h21 with ⟨hi1, hlt, _⟩
      have hnext : (⟨xmax.1 + 1, hi1⟩ : Fin (2 * n)) ∈ Finset.univ.filter fun x ↦ isStart μ x := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isStart_iff, Fin.lt_def]
        exact hlt
      have hle := Finset.le_max' _ _ hnext
      rw [Fin.le_def] at hle
      dsimp at hle
      omega
  exact lt_of_lt_of_eq hlt (card_filter_isStart μ)

/-- No matching of size `n ≥ 1` has `k ≥ n` occurrences of `pattern21`. -/
theorem patternDist_pattern21_eq_zero_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    patternDist pattern21 n k = 0 := by
  rw [patternDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  have hEq : occurrenceCount μ pattern21 = k := (Finset.mem_filter.mp hμ).2
  have hlt := occurrenceCount_pattern21_lt hn μ
  omega

/-- Explicit characterization of an occurrence of `pattern321` at `(i, j)`. -/
theorem hasOccurrence_pattern321_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i j : ℕ) :
    HasOccurrence μ pattern321 i j ↔
      i + 2 < j ∧ j + 2 < 2 * n ∧
        ∃ hi0 : i < 2 * n, ∃ hi1 : i + 1 < 2 * n, ∃ hi2 : i + 2 < 2 * n,
          (μ.val ⟨i, hi0⟩).1 = j + 2 ∧
          (μ.val ⟨i + 1, hi1⟩).1 = j + 1 ∧
          (μ.val ⟨i + 2, hi2⟩).1 = j := by
  rw [hasOccurrence_def]
  constructor
  · rintro ⟨hij, hjn, h⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have h0 := h 0; simpa using h0
    · have h1 := h 1; simpa using h1
    · have h2 := h 2; simpa using h2
  · rintro ⟨hij, hjn, _, _, _, h0, h1, h2⟩
    refine ⟨by omega, by omega, fun s ↦ ?_⟩
    fin_cases s
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- Explicit characterization of an occurrence of `pattern132` at `(i, j)`. -/
theorem hasOccurrence_pattern132_iff {n : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (i j : ℕ) :
    HasOccurrence μ pattern132 i j ↔
      i + 2 < j ∧ j + 2 < 2 * n ∧
        ∃ hi0 : i < 2 * n, ∃ hi1 : i + 1 < 2 * n, ∃ hi2 : i + 2 < 2 * n,
          (μ.val ⟨i, hi0⟩).1 = j ∧
          (μ.val ⟨i + 1, hi1⟩).1 = j + 2 ∧
          (μ.val ⟨i + 2, hi2⟩).1 = j + 1 := by
  rw [hasOccurrence_def]
  constructor
  · rintro ⟨hij, hjn, h⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have h0 := h 0; simpa using h0
    · have h1 := h 1; simpa using h1
    · have h2 := h 2; simpa using h2
  · rintro ⟨hij, hjn, _, _, _, h0, h1, h2⟩
    refine ⟨by omega, by omega, fun s ↦ ?_⟩
    fin_cases s
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- There is 1 matching of size 0, and it has 0 occurrences of `pattern21`. -/
theorem patternDist_pattern21_zero_zero : patternDist pattern21 0 0 = 1 := by
  have hsum := sum_patternDist_eq_doubleFactorial (by omega) pattern21 0
  simpa using hsum

/-- There is 1 matching of size 1, and it has 0 occurrences of `pattern21`. -/
theorem patternDist_pattern21_one_zero : patternDist pattern21 1 0 = 1 := by
  have hsum := sum_patternDist_eq_doubleFactorial (by omega) pattern21 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h1 : patternDist pattern21 1 1 = 0 :=
    patternDist_pattern21_eq_zero_of_le (by omega) (by omega)
  have hdf : (2 * 1 - 1)‼ = 1 := rfl
  omega

/-- No matching of size 1 has a nonzero number of `pattern21` occurrences. -/
theorem patternDist_pattern21_one_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    patternDist pattern21 1 k = 0 :=
  patternDist_pattern21_eq_zero_of_le (by omega) (by omega)

/-- The permutational matching `ofPerm pattern21` of size 2 has exactly 1 occurrence of
`pattern21`. -/
theorem occurrenceCount_ofPerm_pattern21 :
    occurrenceCount (ofPerm pattern21) pattern21 = 1 := by
  have hlt := occurrenceCount_pattern21_lt (n := 2) (by omega) (ofPerm pattern21)
  have hpos : 0 < occurrenceCount (ofPerm pattern21) pattern21 := by
    rw [occurrenceCount_def, Finset.card_pos]
    exact ⟨(⟨0, by omega⟩, ⟨2, by omega⟩),
      (mem_occurrenceFinset _ _ _).mpr (hasOccurrence_ofPerm_self pattern21)⟩
  omega

/-- There is 1 matching of size 2 with 1 occurrence of `pattern21` (namely `ofPerm pattern21`). -/
theorem patternDist_pattern21_two_one : patternDist pattern21 2 1 = 1 := by
  rw [patternDist_def]
  have hfilt : (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * 2)) ↦
      occurrenceCount μ pattern21 = 1) = {ofPerm pattern21} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h1
      have hpos : 0 < occurrenceCount μ pattern21 := by omega
      rw [occurrenceCount_def, Finset.card_pos] at hpos
      rcases hpos with ⟨⟨i, j⟩, hij⟩
      rcases (hasOccurrence_pattern21_iff μ i.1 j.1).mp
        ((mem_occurrenceFinset μ pattern21 _).mp hij) with ⟨hij', hjn, hi, hi1, h0, h1'⟩
      have hi0 : i.1 = 0 := by omega
      have hj2 : j.1 = 2 := by omega
      have hμ0 : μ.val ⟨0, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by
        have h' : (⟨i.1, hi⟩ : Fin 4) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← h', h0, hj2])
      have hμ1 : μ.val ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by
        have h' : (⟨i.1 + 1, hi1⟩ : Fin 4) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← h', h1', hj2])
      refine TauCeti.PerfectMatching.ext_of_eqOn (s := {⟨0, by omega⟩, ⟨1, by omega⟩}) ?_ ?_
      · intro x hx
        fin_cases x
        · simp at hx
        · simp at hx
        · have h2 : μ.val 2 = 1 := μ.apply_eq_of_apply_eq hμ1
          exact Or.inr h2
        · have h3 : μ.val 3 = 0 := μ.apply_eq_of_apply_eq hμ0
          exact Or.inl h3
      · intro x hx
        rcases hx with rfl | rfl
        · rw [hμ0]; apply Fin.ext; exact (ofPerm_val_left pattern21 0).symm
        · rw [hμ1]; apply Fin.ext; exact (ofPerm_val_left pattern21 1).symm
    · rintro rfl
      exact occurrenceCount_ofPerm_pattern21
  rw [hfilt, Finset.card_singleton]

/-- There are 2 matchings of size 2 avoiding `pattern21`. -/
theorem patternDist_pattern21_two_zero : patternDist pattern21 2 0 = 2 := by
  have hsum := sum_patternDist_eq_doubleFactorial (by omega) pattern21 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h2 : patternDist pattern21 2 2 = 0 :=
    patternDist_pattern21_eq_zero_of_le (by omega) (by omega)
  have h1 : patternDist pattern21 2 1 = 1 := patternDist_pattern21_two_one
  have hdf : (2 * 2 - 1)‼ = 3 := rfl
  omega

end SpecificPatterns

section ErrataWitness

/-- Variant occurrence predicate imposing the tighter right-endpoint bound `j + p ≤ n` (rather
than `j + p ≤ 2 * n`), together with `i + p ≤ j` and `μ(i + s) = j + π⁻¹(s)` for all `s`. -/
def HasOccurrenceLiteral {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (i j : ℕ) : Prop :=
  ∃ hij : i + p ≤ j, ∃ hjn : j + p ≤ n,
    ∀ s : Fin p, (μ.val ⟨i + s.1, by omega⟩).1 = j + (π⁻¹ s).1

/-- Defining equivalence for `HasOccurrenceLiteral`. -/
theorem hasOccurrenceLiteral_def {n p : ℕ} (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    (π : Equiv.Perm (Fin p)) (i j : ℕ) :
    HasOccurrenceLiteral μ π i j ↔
      ∃ hij : i + p ≤ j, ∃ hjn : j + p ≤ n,
        ∀ s : Fin p, (μ.val ⟨i + s.1, by omega⟩).1 = j + (π⁻¹ s).1 := by rfl

/-- The size-2 permutational matching `ofPerm pattern21` admits no position `(i, j)` satisfying
`HasOccurrenceLiteral`, showing that the half-size bound `j + p ≤ n` is too restrictive. -/
theorem not_hasOccurrenceLiteral_ofPerm_pattern21 :
    ¬ ∃ i j : ℕ, HasOccurrenceLiteral (ofPerm pattern21) pattern21 i j := by
  rintro ⟨i, j, hij, hjn, _⟩
  omega

end ErrataWitness

end Papers.arxiv_2404_18802

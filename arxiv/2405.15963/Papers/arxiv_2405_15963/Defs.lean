module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ListUpdate.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn

/-!
# Online Learning Minimum Linear Arrangement: Core Definitions and Clique Characterization

This module defines the core mathematical objects for the online learning Minimum Linear
Arrangement (MinLA) problem from Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk,
and Stefan Schmid, *Learning Minimum Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`).

## Main definitions

* `Papers.arxiv_2405_15963.leftOfSet`: ordered pairs `(x, y)` with `π x < π y` (`L_π`).
* `Papers.arxiv_2405_15963.pairSet`: cross-pairs `L_{T, U} = T × U ∪ U × T`.
* `Papers.arxiv_2405_15963.kendallDist`: Kendall's tau distance `|L_{π₁} \ L_{π₂}|`, bridged to
  `Cslib.DataStructure.ListUpdate.inversions` and minimum adjacent-swap distance.
* `Papers.arxiv_2405_15963.laCost`, `Papers.arxiv_2405_15963.IsMinLA`: linear arrangement
  stretch objective `∑_{(x,y) ∈ E} |π(x) - π(y)|` and MinLA optimality.
* `Papers.arxiv_2405_15963.compFinset`, `Papers.arxiv_2405_15963.components`: connected
  component vertex sets `𝒞(G)`.
* `Papers.arxiv_2405_15963.IsContiguous`, `Papers.arxiv_2405_15963.IsCliqueGraph`: contiguous
  blocks in a permutation and collections of disjoint cliques.

## Main results

* `kendallDist_eq_inversions`, `kendallDist_eq_min_adj_swaps`: equivalence of `kendallDist` with
  `Cslib.DataStructure.ListUpdate.inversions` and minimum adjacent-transposition distance.
* `isMinLA_cliqueGraph_iff`: a permutation is a MinLA of a clique graph iff every connected
  component occupies a contiguous interval.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.ListUpdate

/-! ### Permutations, `L_π`, and Kendall's tau distance -/

/-- Convert a position permutation `π : Equiv.Perm (Fin n)` (mapping each vertex to its position)
into the arrangement list `[π⁻¹ 0, π⁻¹ 1, ..., π⁻¹ (n - 1)]`. -/
def permToList {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Fin n) :=
  List.ofFn π.symm

/-- `permToList π` is a valid arrangement of `Fin n`. -/
theorem isArrangement_permToList {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsArrangement (permToList π) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [permToList, List.nodup_ofFn]
    exact π.symm.injective
  · rw [permToList, List.mem_ofFn]
    exact ⟨π x, π.symm_apply_apply x⟩

/-- The index of vertex `x` in `permToList π` equals its position `(π x).val`. -/
@[simp]
theorem idxOf_permToList {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    (permToList π).idxOf x = (π x).val := by
  have hnodup := (isArrangement_permToList π).1
  have hlen : (π x).val < (permToList π).length := by
    simp only [permToList, List.length_ofFn, Fin.is_lt]
  have hget : (permToList π)[(π x).val]'hlen = x := by
    simp only [permToList, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  have h := List.Nodup.idxOf_getElem hnodup (π x).val hlen
  rwa [hget] at h

/-- Construct a position permutation `Equiv.Perm (Fin n)` from any arrangement list `l`. -/
def listToPerm {n : ℕ} (l : List (Fin n)) (hl : IsArrangement l) : Equiv.Perm (Fin n) :=
  have hlen : l.length = n := by simpa only [Fintype.card_fin] using hl.length_eq
  { toFun := fun x ↦ ⟨l.idxOf x, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hl.2 x)) hlen⟩
    invFun := fun i ↦ l[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm)
    left_inv := fun x ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem (hl.2 x))
    right_inv := fun i ↦
      Fin.ext (List.Nodup.idxOf_getElem hl.1 i.val (lt_of_lt_of_eq i.isLt hlen.symm)) }

/-- The position of `x` under `listToPerm l hl` is `l.idxOf x`. -/
@[simp]
theorem listToPerm_apply_val {n : ℕ} (l : List (Fin n)) (hl : IsArrangement l) (x : Fin n) :
    ((listToPerm l hl) x).val = l.idxOf x := by
  unfold listToPerm
  rfl

/-- Set `L_π` of ordered pairs `(x, y)` such that `x` lies to the left of `y` in `π`. -/
def leftOfSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ π p.1 < π p.2

/-- Membership characterization for `leftOfSet`. -/
theorem mem_leftOfSet {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ leftOfSet π ↔ π p.1 < π p.2 := by
  simp only [leftOfSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Pairwise product `L_{T, U} = T × U ∪ U × T` of pairs with one node in `T` and one in `U`. -/
def pairSet {n : ℕ} (T U : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  T ×ˢ U ∪ U ×ˢ T

/-- Membership characterization for `pairSet`. -/
theorem mem_pairSet {n : ℕ} {T U : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ pairSet T U ↔ (p.1 ∈ T ∧ p.2 ∈ U) ∨ (p.1 ∈ U ∧ p.2 ∈ T) := by
  simp only [pairSet, Finset.mem_union, Finset.mem_product]

/-- Kendall's tau distance between two permutations: `|L_{π₁} \ L_{π₂}|`. -/
def kendallDist {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : ℕ :=
  (leftOfSet π₁ \ leftOfSet π₂).card

/-- Unfolding characterization of `kendallDist` as `(leftOfSet π₁ \ leftOfSet π₂).card`. -/
theorem kendallDist_eq_card_sdiff {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    kendallDist π₁ π₂ = (leftOfSet π₁ \ leftOfSet π₂).card := by rfl

/-- `L_{π₁} \ L_{π₂}` coincides with `ListUpdate.inversionSet` on `permToList`. -/
theorem leftOfSet_sdiff_eq_inversionSet {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    leftOfSet π₁ \ leftOfSet π₂ = inversionSet (permToList π₁) (permToList π₂) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_sdiff, mem_leftOfSet, mem_inversionSet, idxOf_permToList]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ h1
    have hne2 : (π₂ x).val ≠ (π₂ y).val := fun h ↦ hne (π₂.injective (Fin.ext h))
    have hle : (π₂ y).val ≤ (π₂ x).val := not_lt.mp h2
    exact lt_of_le_of_ne hle (Ne.symm hne2)
  · rintro ⟨h1, h2⟩
    exact ⟨h1, not_lt.mpr (le_of_lt h2)⟩

/-- `kendallDist` coincides with `Cslib.DataStructure.ListUpdate.inversions`. -/
theorem kendallDist_eq_inversions {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    kendallDist π₁ π₂ = inversions (permToList π₁) (permToList π₂) := by
  rw [kendallDist, inversions, leftOfSet_sdiff_eq_inversionSet]

/-- Zero distance to self. -/
@[simp]
theorem kendallDist_self {n : ℕ} (π : Equiv.Perm (Fin n)) : kendallDist π π = 0 := by
  rw [kendallDist_eq_inversions, inversions_self]

/-- Symmetry of Kendall's tau distance. -/
theorem kendallDist_comm {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    kendallDist π₁ π₂ = kendallDist π₂ π₁ := by
  rw [kendallDist_eq_inversions, kendallDist_eq_inversions, inversions_comm]

/-- Triangle inequality for Kendall's tau distance. -/
theorem kendallDist_triangle {n : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin n)) :
    kendallDist π₁ π₃ ≤ kendallDist π₁ π₂ + kendallDist π₂ π₃ := by
  rw [kendallDist_eq_inversions, kendallDist_eq_inversions, kendallDist_eq_inversions]
  exact inversions_triangle (permToList π₁) (isArrangement_permToList π₂) (permToList π₃)

/-- Upper bound `2 * d(π₁, π₂) ≤ n * (n - 1)`. -/
theorem two_mul_kendallDist_le {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    2 * kendallDist π₁ π₂ ≤ n * (n - 1) := by
  rw [kendallDist_eq_inversions]
  simpa only [Fintype.card_fin] using two_mul_inversions_le (permToList π₁) (permToList π₂)

/-- `d(π₁, π₂) ≤ n.choose 2`. -/
theorem kendallDist_le_choose_two {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    kendallDist π₁ π₂ ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  have h := two_mul_kendallDist_le π₁ π₂
  omega

/-- Membership in `leftOfSet π₁ \ leftOfSet π₂`. -/
theorem mem_leftOfSet_sdiff {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} {x y : Fin n} :
    (x, y) ∈ leftOfSet π₁ \ leftOfSet π₂ ↔ π₁ x < π₁ y ∧ π₂ y < π₂ x := by
  rw [leftOfSet_sdiff_eq_inversionSet, mem_inversionSet]
  simp only [idxOf_permToList]
  rfl

/-- `kendallDist π₁ π₂ = 0` iff `π₁ = π₂`. -/
theorem kendallDist_eq_zero_iff {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} :
    kendallDist π₁ π₂ = 0 ↔ π₁ = π₂ := by
  constructor
  · intro h
    rw [kendallDist, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h
    have hmono : StrictMono (π₂ ∘ π₁.symm) := by
      intro i j hij
      have h1 : π₁ (π₁.symm i) < π₁ (π₁.symm j) := by simpa using hij
      have hne : π₁.symm i ≠ π₁.symm j := fun heq ↦ (ne_of_lt hij) (π₁.symm.injective heq)
      have hnot := h (π₁.symm i, π₁.symm j)
      rw [mem_leftOfSet_sdiff] at hnot
      have hle : π₂ (π₁.symm i) ≤ π₂ (π₁.symm j) := not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩
      exact lt_of_le_of_ne hle (fun heq ↦ hne (π₂.injective heq))
    have hid : ∀ i : Fin n, (π₂ ∘ π₁.symm) i = i := by
      intro i
      have h1 : i ≤ (π₂ ∘ π₁.symm) i := hmono.id_le i
      have hsymm : StrictMono (π₁ ∘ π₂.symm) := by
        intro a b hab
        by_contra hge
        have hle : (π₁ ∘ π₂.symm) b ≤ (π₁ ∘ π₂.symm) a := not_lt.mp hge
        have hba := hmono.monotone hle
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hba
        exact (not_le_of_gt hab) hba
      have h2 : (π₂ ∘ π₁.symm) i ≤ i := by
        have hi := hsymm.id_le ((π₂ ∘ π₁.symm) i)
        simpa only [Function.comp_apply, id_eq, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply] using hi
      exact le_antisymm h2 h1
    ext x
    have hx := hid (π₁ x)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx
    exact congr_arg Fin.val hx.symm
  · rintro rfl
    exact kendallDist_self π₁

/-- Right-invariance of Kendall's tau distance under relabeling vertices by a permutation. -/
theorem kendallDist_mul_right {n : ℕ} (π₁ π₂ τ : Equiv.Perm (Fin n)) :
    kendallDist (π₁ * τ) (π₂ * τ) = kendallDist π₁ π₂ := by
  unfold kendallDist
  refine Finset.card_equiv (Equiv.prodCongr τ τ) ?_
  rintro ⟨x, y⟩
  simp only [Equiv.prodCongr_apply, Prod.map_apply, mem_leftOfSet_sdiff, Equiv.Perm.mul_apply]

/-! ### Adjacent-transposition characterization of Kendall's tau distance -/

/-- Two permutations differ by a single adjacent swap when one is obtained by swapping the two
elements occupying consecutive positions `i` and `i + 1`. -/
def IsAdjSwap {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n),
    π₂ = Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ * π₁

/-- A single adjacent swap has Kendall's tau distance `1`. -/
theorem kendallDist_of_isAdjSwap {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : IsAdjSwap π₁ π₂) : kendallDist π₁ π₂ = 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  set p : Fin n := ⟨i, by omega⟩
  set q : Fin n := ⟨i + 1, hi⟩
  have hpq : p < q := by simp [p, q]
  have hset : leftOfSet π₁ \ leftOfSet (Equiv.swap p q * π₁) = {(π₁.symm p, π₁.symm q)} := by
    ext ⟨x, y⟩
    simp only [mem_leftOfSet_sdiff, Finset.mem_singleton, Prod.mk.injEq, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hxp : π₁ x = p
      · by_cases hyq : π₁ y = q
        · exact ⟨((Equiv.symm_apply_eq π₁).mpr hxp.symm).symm,
            ((Equiv.symm_apply_eq π₁).mpr hyq.symm).symm⟩
        · have hyne : π₁ y ≠ p := ne_of_gt (hxp ▸ h1)
          rw [hxp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyne hyq] at h2
          have h1' : i < (π₁ y).val := by rw [hxp] at h1; exact h1
          have hyq' : (π₁ y).val ≠ i + 1 := fun heq ↦ hyq (Fin.ext heq)
          have h2' : (π₁ y).val < i + 1 := h2
          omega
      · by_cases hxq : π₁ x = q
        · have hyne_p : π₁ y ≠ p := ne_of_gt (lt_trans hpq (hxq ▸ h1))
          have hyne_q : π₁ y ≠ q := ne_of_gt (hxq ▸ h1)
          rw [hxq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyne_p hyne_q] at h2
          have h1' : i + 1 < (π₁ y).val := by rw [hxq] at h1; exact h1
          have h2' : (π₁ y).val < i := h2
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq] at h2
          by_cases hyp : π₁ y = p
          · rw [hyp, Equiv.swap_apply_left] at h2
            have h1' : (π₁ x).val < i := by rw [hyp] at h1; exact h1
            have h2' : i + 1 < (π₁ x).val := h2
            omega
          · by_cases hyq : π₁ y = q
            · rw [hyq, Equiv.swap_apply_right] at h2
              have h1' : (π₁ x).val < i + 1 := by rw [hyq] at h1; exact h1
              have h2' : i < (π₁ x).val := h2
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq] at h2
              exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rintro ⟨rfl, rfl⟩
      simp only [Equiv.apply_symm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨hpq, hpq⟩
  rw [kendallDist, hset, Finset.card_singleton]

/-- Predicate that `π₁` can be transformed into `π₂` using exactly `m` adjacent swaps. -/
inductive AdjSwapReach {n : ℕ} : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ → Prop
  | refl (π : Equiv.Perm (Fin n)) : AdjSwapReach π π 0
  | step {π₁ π₂ π₃ : Equiv.Perm (Fin n)} {m : ℕ} :
      IsAdjSwap π₁ π₂ → AdjSwapReach π₂ π₃ m → AdjSwapReach π₁ π₃ (m + 1)

/-- Any sequence of `m` adjacent swaps from `π₁` to `π₂` satisfies `kendallDist π₁ π₂ ≤ m`. -/
theorem kendallDist_le_of_adjSwapReach {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} {m : ℕ}
    (h : AdjSwapReach π₁ π₂ m) : kendallDist π₁ π₂ ≤ m := by
  induction h with
  | refl π => simp
  | @step σ₁ σ₂ σ₃ _ hswap _ ih =>
    have h1 := kendallDist_of_isAdjSwap hswap
    have htri := kendallDist_triangle σ₁ σ₂ σ₃
    omega

/-- There always exists a sequence of exactly `kendallDist π₁ π₂` adjacent swaps transforming `π₁`
into `π₂`. -/
theorem adjSwapReach_kendallDist {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    AdjSwapReach π₁ π₂ (kendallDist π₁ π₂) := by
  suffices ∀ d (σ₁ σ₂ : Equiv.Perm (Fin n)), kendallDist σ₁ σ₂ = d → AdjSwapReach σ₁ σ₂ d from
    this (kendallDist π₁ π₂) π₁ π₂ rfl
  intro d
  induction d with
  | zero =>
    intro σ₁ σ₂ h
    rw [kendallDist_eq_zero_iff] at h
    subst h
    exact AdjSwapReach.refl σ₁
  | succ d ih =>
    intro σ₁ σ₂ h
    have hex : ∃ (i : ℕ) (hi : i + 1 < n),
        σ₂ (σ₁.symm ⟨i + 1, hi⟩) < σ₂ (σ₁.symm ⟨i, by omega⟩) := by
      by_contra hno
      push Not at hno
      have hmono : ∀ (a b : Fin n), a ≤ b → σ₂ (σ₁.symm a) ≤ σ₂ (σ₁.symm b) := by
        intro a b hab
        obtain ⟨k, hk⟩ : ∃ k, b.val = a.val + k := ⟨b.val - a.val, by omega⟩
        induction k generalizing b with
        | zero =>
          have : a = b := Fin.ext (by omega)
          subst this; exact le_rfl
        | succ k ihk =>
          have hb' : a.val + k < n := by omega
          have hstep : σ₂ (σ₁.symm ⟨a.val + k, hb'⟩) ≤ σ₂ (σ₁.symm b) := by
            have hlt : a.val + k + 1 < n := by omega
            have hno_k := hno (a.val + k) hlt
            have hb_eq : (⟨a.val + k + 1, hlt⟩ : Fin n) = b := by
              apply Fin.ext
              dsimp only
              omega
            rwa [hb_eq] at hno_k
          exact le_trans (ihk ⟨a.val + k, hb'⟩ (by simp [Fin.le_iff_val_le_val]) rfl) hstep
      have h0 : kendallDist σ₁ σ₂ = 0 := by
        rw [kendallDist, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x, y⟩ hxy
        rw [mem_leftOfSet_sdiff] at hxy
        have := hmono (σ₁ x) (σ₁ y) (le_of_lt hxy.1)
        simp only [Equiv.symm_apply_apply] at this
        exact (not_le_of_gt hxy.2) this
      omega
    obtain ⟨i, hi, hlt⟩ := hex
    set p : Fin n := ⟨i, by omega⟩
    set q : Fin n := ⟨i + 1, hi⟩
    set σ₁' : Equiv.Perm (Fin n) := Equiv.swap p q * σ₁
    have hswap : IsAdjSwap σ₁ σ₁' := ⟨i, hi, rfl⟩
    have hsdiff :
        leftOfSet σ₁ \ leftOfSet σ₂ =
          insert (σ₁.symm p, σ₁.symm q) (leftOfSet σ₁' \ leftOfSet σ₂) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_insert, Prod.mk.injEq, mem_leftOfSet_sdiff, σ₁',
        Equiv.Perm.mul_apply]
      have hpq : p < q := by simp [p, q]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hxy : x = σ₁.symm p ∧ y = σ₁.symm q
        · exact Or.inl hxy
        · right
          refine ⟨?_, h2⟩
          by_cases hxp : σ₁ x = p
          · have hyne_p : σ₁ y ≠ p := ne_of_gt (hxp ▸ h1)
            have hyne_q : σ₁ y ≠ q := fun hyq ↦ hxy
              ⟨((Equiv.symm_apply_eq σ₁).mpr hxp.symm).symm,
                ((Equiv.symm_apply_eq σ₁).mpr hyq.symm).symm⟩
            rw [hxp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyne_p hyne_q]
            have h1' : i < (σ₁ y).val := by rw [hxp] at h1; exact h1
            have hyq' : (σ₁ y).val ≠ i + 1 := fun heq ↦ hyne_q (Fin.ext heq)
            change i + 1 < (σ₁ y).val; omega
          · by_cases hxq : σ₁ x = q
            · have hyne_p : σ₁ y ≠ p := ne_of_gt (lt_trans hpq (hxq ▸ h1))
              have hyne_q : σ₁ y ≠ q := ne_of_gt (hxq ▸ h1)
              rw [hxq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyne_p hyne_q]
              exact lt_trans hpq (hxq ▸ h1)
            · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
              by_cases hyp : σ₁ y = p
              · rw [hyp, Equiv.swap_apply_left]
                exact lt_trans (hyp ▸ h1) hpq
              · by_cases hyq : σ₁ y = q
                · rw [hyq, Equiv.swap_apply_right]
                  have h1' : (σ₁ x).val < i + 1 := by rw [hyq] at h1; exact h1
                  have hxp' : (σ₁ x).val ≠ i := fun heq ↦ hxp (Fin.ext heq)
                  change (σ₁ x).val < i; omega
                · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq]
                  exact h1
      · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
        · exact ⟨by simp [p, q], hlt⟩
        · refine ⟨?_, h2⟩
          by_cases hxp : σ₁ x = p
          · rw [hxp, Equiv.swap_apply_left] at h1
            by_cases hyp : σ₁ y = p
            · rw [hyp, Equiv.swap_apply_left] at h1; exact absurd h1 (lt_irrefl _)
            · by_cases hyq : σ₁ y = q
              · rw [hyq, Equiv.swap_apply_right] at h1
                exact absurd (lt_trans hpq h1) (lt_irrefl _)
              · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq] at h1
                exact hxp.symm ▸ lt_trans hpq h1
          · by_cases hxq : σ₁ x = q
            · rw [hxq, Equiv.swap_apply_right] at h1
              by_cases hyp : σ₁ y = p
              · exfalso
                have hx_eq : x = σ₁.symm q := ((Equiv.symm_apply_eq σ₁).mpr hxq.symm).symm
                have hy_eq : y = σ₁.symm p := ((Equiv.symm_apply_eq σ₁).mpr hyp.symm).symm
                rw [hx_eq, hy_eq] at h2
                exact absurd (lt_trans h2 hlt) (lt_irrefl _)
              · by_cases hyq : σ₁ y = q
                · rw [hyq, Equiv.swap_apply_right] at h1; exact absurd h1 (lt_irrefl _)
                · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq] at h1
                  have h1' : i < (σ₁ y).val := h1
                  have hyq' : (σ₁ y).val ≠ i + 1 := fun heq ↦ hyq (Fin.ext heq)
                  rw [hxq]; change i + 1 < (σ₁ y).val; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq] at h1
              by_cases hyp : σ₁ y = p
              · rw [hyp, Equiv.swap_apply_left] at h1
                have h1' : (σ₁ x).val < i + 1 := h1
                have hxp' : (σ₁ x).val ≠ i := fun heq ↦ hxp (Fin.ext heq)
                rw [hyp]; change (σ₁ x).val < i; omega
              · by_cases hyq : σ₁ y = q
                · rw [hyq, Equiv.swap_apply_right] at h1
                  exact hyq.symm ▸ lt_trans h1 hpq
                · rw [Equiv.swap_apply_of_ne_of_ne hyp hyq] at h1
                  exact h1
    have hnotmem : (σ₁.symm p, σ₁.symm q) ∉ leftOfSet σ₁' \ leftOfSet σ₂ := by
      rw [mem_leftOfSet_sdiff]
      rintro ⟨h1, _⟩
      simp only [σ₁', Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, p, q, Fin.lt_def] at h1
      omega
    have hdist' : kendallDist σ₁' σ₂ = d := by
      have hcard := congr_arg Finset.card hsdiff
      rw [Finset.card_insert_of_notMem hnotmem] at hcard
      change kendallDist σ₁ σ₂ = kendallDist σ₁' σ₂ + 1 at hcard
      omega
    exact AdjSwapReach.step hswap (ih σ₁' σ₂ hdist')

/-- Kendall's tau distance is the minimum number of adjacent swaps transforming `π₁` into `π₂`. -/
theorem kendallDist_eq_min_adj_swaps {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    AdjSwapReach π₁ π₂ (kendallDist π₁ π₂) ∧
      ∀ m, AdjSwapReach π₁ π₂ m → kendallDist π₁ π₂ ≤ m :=
  ⟨adjSwapReach_kendallDist π₁ π₂, fun _ hm ↦ kendallDist_le_of_adjSwapReach hm⟩

/-! ### Linear arrangement cost and MinLA -/

/-- Stretch `|π(u) - π(v)|` of an edge `{u, v}` under permutation `π`. -/
def edgeStretch {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) : ℕ :=
  ((π u : ℤ) - (π v : ℤ)).natAbs

theorem edgeStretch_comm {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    edgeStretch π u v = edgeStretch π v u := by
  unfold edgeStretch
  rw [← Int.natAbs_neg, neg_sub]

theorem edgeStretch_pos_of_ne {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n} (h : u ≠ v) :
    1 ≤ edgeStretch π u v := by
  have hne : (π u : ℤ) ≠ (π v : ℤ) := by
    intro heq
    exact h (π.injective (Fin.ext (Int.ofNat.inj heq)))
  have : ((π u : ℤ) - (π v : ℤ)).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact sub_ne_zero.mpr hne
  exact Nat.pos_of_ne_zero this

theorem edgeStretch_eq_sub_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n}
    (h : π u < π v) : edgeStretch π u v = (π v).val - (π u).val := by
  have hlt : (π u).val < (π v).val := h
  unfold edgeStretch
  omega

/-- Stretch `|π(u) - π(v)| = 1` iff `π(u)` and `π(v)` are consecutive positions. -/
theorem edgeStretch_eq_one_iff {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n} :
    edgeStretch π u v = 1 ↔ (π u).val + 1 = (π v).val ∨ (π v).val + 1 = (π u).val := by
  unfold edgeStretch
  omega

/-- Total linear arrangement stretch `∑_{{x, y} ∈ E(G)} |π(x) - π(y)|`. -/
noncomputable def laCost {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeStretch π, edgeStretch_comm π⟩ e

/-- Explicit edge-sum formula for `laCost G π` under any `Fintype G.edgeSet` instance. -/
theorem laCost_eq {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (π : Equiv.Perm (Fin n)) :
    laCost G π = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeStretch π, edgeStretch_comm π⟩ e := by
  unfold laCost
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e
  simp only [SimpleGraph.edgeFinset, Set.mem_toFinset]

/-- A permutation `π` is a Minimum Linear Arrangement (MinLA) of `G` if it minimizes `laCost G`. -/
def IsMinLA {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), laCost G π ≤ laCost G σ

/-- Characterization of `IsMinLA`. -/
theorem isMinLA_iff {n : ℕ} {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)} :
    IsMinLA G π ↔ ∀ σ : Equiv.Perm (Fin n), laCost G π ≤ laCost G σ :=
  Iff.rfl

/-- Degree of vertex `v` in `G` (classical, avoiding `Fintype` instance parameters). -/
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

/-- `vertexDegree G v` equals Mathlib's `SimpleGraph.degree` for any `Fintype` instance. -/
theorem vertexDegree_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [Fintype (G.neighborSet v)] : vertexDegree G v = G.degree v := by
  classical
  unfold vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]

/-- `vertexDegree G v` counts the `G`-neighbors of `v` in `Fin n`. -/
theorem vertexDegree_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidablePred (G.Adj v)] :
    vertexDegree G v = (Finset.univ.filter (G.Adj v)).card := by
  unfold vertexDegree
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
theorem vertexDegree_bot {n : ℕ} (v : Fin n) :
    vertexDegree (⊥ : SimpleGraph (Fin n)) v = 0 := by
  classical
  rw [vertexDegree_eq_card_filter]
  simp

/-- Every permutation has zero linear arrangement cost on the empty graph. -/
@[simp]
theorem laCost_bot {n : ℕ} (π : Equiv.Perm (Fin n)) : laCost (⊥ : SimpleGraph (Fin n)) π = 0 := by
  suffices ∀ G : SimpleGraph (Fin n), G = ⊥ → laCost G π = 0 from this ⊥ rfl
  intro G hG
  unfold laCost
  refine Finset.sum_eq_zero fun e he ↦ ?_
  classical
  have hmem : e ∈ G.edgeSet := by
    simpa only [SimpleGraph.edgeFinset, Set.mem_toFinset] using he
  subst hG
  exact absurd hmem (by simp)

/-- Every permutation is a MinLA of the empty graph `⊥`. -/
theorem isMinLA_bot {n : ℕ} (π : Equiv.Perm (Fin n)) : IsMinLA (⊥ : SimpleGraph (Fin n)) π := by
  intro σ
  simp only [laCost_bot, le_refl]

/-- Every finite graph admits at least one MinLA. -/
theorem exists_isMinLA {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ π, IsMinLA G π := by
  obtain ⟨π, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n))) (laCost G)
      ⟨1, Finset.mem_univ _⟩
  exact ⟨π, fun σ ↦ hmin σ (Finset.mem_univ σ)⟩

/-! ### Connected components, contiguous blocks, and clique graphs -/

/-- The vertex finset of the connected component of `v` in `G`. -/
noncomputable def compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (G.Reachable v)

theorem mem_compFinset {n : ℕ} {G : SimpleGraph (Fin n)} {v u : Fin n} :
    u ∈ compFinset G v ↔ G.Reachable v u := by
  classical
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem self_mem_compFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ compFinset G v :=
  mem_compFinset.mpr (SimpleGraph.Reachable.refl v)

theorem compFinset_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (compFinset G v).Nonempty :=
  ⟨v, self_mem_compFinset G v⟩

theorem compFinset_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    compFinset G u = compFinset G v ↔ G.Reachable u v := by
  constructor
  · intro h
    have : v ∈ compFinset G u := h ▸ self_mem_compFinset G v
    exact mem_compFinset.mp this
  · intro huv
    ext w
    simp only [mem_compFinset]
    exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩

theorem compFinset_disjoint_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : compFinset G u ≠ compFinset G v) : Disjoint (compFinset G u) (compFinset G v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact h (compFinset_eq_iff.mpr ((mem_compFinset.mp hwu).trans (mem_compFinset.mp hwv).symm))

/-- The finset `𝒞(G)` of connected component vertex sets of `G`. -/
noncomputable def components {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.image (compFinset G)

theorem mem_components_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} :
    C ∈ components G ↔ ∃ v : Fin n, compFinset G v = C := by
  classical
  simp only [components, Finset.mem_image, Finset.mem_univ, true_and]

theorem compFinset_mem_components {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    compFinset G v ∈ components G :=
  mem_components_iff.mpr ⟨v, rfl⟩

theorem nonempty_of_mem_components {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hC : C ∈ components G) : C.Nonempty := by
  obtain ⟨v, rfl⟩ := mem_components_iff.mp hC
  exact compFinset_nonempty G v

theorem disjoint_of_mem_components {n : ℕ} {G : SimpleGraph (Fin n)} {C₁ C₂ : Finset (Fin n)}
    (h₁ : C₁ ∈ components G) (h₂ : C₂ ∈ components G) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨u, rfl⟩ := mem_components_iff.mp h₁
  obtain ⟨v, rfl⟩ := mem_components_iff.mp h₂
  exact compFinset_disjoint_of_ne hne

theorem compFinset_eq_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hC : C ∈ components G) {v : Fin n} (hv : v ∈ C) : compFinset G v = C := by
  obtain ⟨u, rfl⟩ := mem_components_iff.mp hC
  exact compFinset_eq_iff.mpr (mem_compFinset.mp hv).symm

theorem sum_card_components {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ C ∈ components G, C.card = n := by
  classical
  have hbi : (components G).biUnion id = (Finset.univ : Finset (Fin n)) := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨compFinset G v, compFinset_mem_components G v, self_mem_compFinset G v⟩
  have hcard : ((components G).biUnion id).card = ∑ C ∈ components G, C.card :=
    Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne ↦ disjoint_of_mem_components h₁ h₂ hne
  rw [hbi, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

theorem components_bot_card {n : ℕ} : (components (⊥ : SimpleGraph (Fin n))).card = n := by
  classical
  have hinj : Function.Injective (compFinset (⊥ : SimpleGraph (Fin n))) := by
    intro u v h
    have hreach := compFinset_eq_iff.mp h
    exact (SimpleGraph.reachable_bot (u := u) (v := v)).mp hreach
  simp only [components, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem compFinset_bot {n : ℕ} (v : Fin n) :
    compFinset (⊥ : SimpleGraph (Fin n)) v = {v} := by
  ext u
  simp only [mem_compFinset, SimpleGraph.reachable_bot, Finset.mem_singleton, eq_comm]

theorem card_components_le {n : ℕ} (G : SimpleGraph (Fin n)) : (components G).card ≤ n := by
  have hsum := sum_card_components G
  have hge : (components G).card ≤ ∑ C ∈ components G, C.card := by
    calc (components G).card = ∑ _C ∈ components G, 1 := by simp
      _ ≤ ∑ C ∈ components G, C.card :=
        Finset.sum_le_sum fun C hC ↦ Finset.card_pos.mpr (nonempty_of_mem_components hC)
  omega

/-- A vertex set `S` is contiguous in `π` if no vertex outside `S` lies strictly between two
vertices of `S`. -/
def IsContiguous {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z : Fin n, π x < π z → π z < π y → z ∈ S

/-- Characterization of `IsContiguous`. -/
theorem isContiguous_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} :
    IsContiguous π S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z : Fin n, π x < π z → π z < π y → z ∈ S :=
  Iff.rfl

theorem isContiguous_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    IsContiguous π {v} := by
  intro x hx y hy z hxz hzy
  simp only [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  exact absurd (lt_trans hxz hzy) (lt_irrefl _)

/-- Two disjoint nonempty contiguous blocks in `π` have one completely to the left of the other. -/
theorem block_left_or_right {n : ℕ} {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)}
    (hS : IsContiguous π S) (hT : IsContiguous π T) (hdisj : Disjoint S T) :
    (∀ x ∈ S, ∀ y ∈ T, π x < π y) ∨ (∀ y ∈ T, ∀ x ∈ S, π y < π x) := by
  by_cases hSne : S.Nonempty
  · by_cases hTne : T.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hSne
      obtain ⟨y₀, hy₀⟩ := hTne
      have hne : x₀ ≠ y₀ := fun h ↦ Finset.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
      rcases lt_or_gt_of_ne (fun h ↦ hne (π.injective h)) with hlt | hgt
      · left
        intro x hx y hy
        by_contra hge
        have hne' : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        have hyx : π y < π x := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hne' (π.injective h.symm))
        rcases lt_or_ge (π y) (π x₀) with hyx0 | hx0y
        · have hx0_in_T : x₀ ∈ T := hT y hy y₀ hy₀ x₀ hyx0 hlt
          exact Finset.disjoint_left.mp hdisj hx₀ hx0_in_T
        · rcases eq_or_lt_of_le hx0y with heq | hx0y'
          · exact Finset.disjoint_left.mp hdisj hx₀ (π.injective heq ▸ hy)
          · have hy_in_S : y ∈ S := hS x₀ hx₀ x hx y hx0y' hyx
            exact Finset.disjoint_left.mp hdisj hy_in_S hy
      · right
        intro y hy x hx
        by_contra hge
        have hne' : y ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        have hxy : π x < π y := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hne' (π.injective h.symm))
        rcases lt_or_ge (π x) (π y₀) with hxy0 | hy0x
        · have hy0_in_S : y₀ ∈ S := hS x hx x₀ hx₀ y₀ hxy0 hgt
          exact Finset.disjoint_left.mp hdisj hy0_in_S hy₀
        · rcases eq_or_lt_of_le hy0x with heq | hy0x'
          · exact Finset.disjoint_left.mp hdisj (π.injective heq ▸ hx) hy₀
          · have hx_in_T : x ∈ T := hT y₀ hy₀ y hy x hy0x' hxy
            exact Finset.disjoint_left.mp hdisj hx hx_in_T
    · left; intro _ _ y hy; exact absurd ⟨y, hy⟩ hTne
  · left; intro x hx; exact absurd ⟨x, hx⟩ hSne

/-- A graph `G` is a collection of disjoint cliques (cluster graph) iff reachability implies
adjacency on distinct vertices. -/
def IsCliqueGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Reachable u v → u ≠ v → G.Adj u v

/-- Characterization of `IsCliqueGraph`. -/
theorem isCliqueGraph_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsCliqueGraph G ↔ ∀ u v : Fin n, G.Reachable u v → u ≠ v → G.Adj u v :=
  Iff.rfl

theorem isCliqueGraph_bot {n : ℕ} : IsCliqueGraph (⊥ : SimpleGraph (Fin n)) := by
  intro u v h hne
  exact absurd ((SimpleGraph.reachable_bot (u := u) (v := v)).mp h) hne

/-- The sorted list of positions occupied by `S` under `π`. -/
private def sortedPos {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : List ℕ :=
  (S.image fun v ↦ (π v).val).sort (· ≤ ·)

private theorem sortedPos_length {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (sortedPos π S).length = S.card := by
  rw [sortedPos, Finset.length_sort, Finset.card_image_of_injective]
  intro a b h
  exact π.injective (Fin.ext h)

private theorem sortedPos_pairwise_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (sortedPos π S).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort (S.image fun v ↦ (π v).val) (· ≤ ·)
  have hnd := Finset.sort_nodup (S.image fun v ↦ (π v).val) (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

/-- Sum of pairwise distances in a strictly increasing list of length `k` is at least
`∑ a < b < k, (b - a)`, with equality iff consecutive elements differ by `1`. -/
private theorem sum_diff_ge_consecutive (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    (∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then j.val - i.val else 0) ≤
      (∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then L[j] - L[i] else 0) ∧
    ((∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then j.val - i.val else 0) =
      (∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then L[j] - L[i] else 0) ↔
      ∀ (i j : Fin L.length), i < j → L[j] - L[i] = j.val - i.val) := by
  have hstrict : StrictMono fun i : Fin L.length ↦ L[i] := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hL i.val j.val i.isLt j.isLt hij
  have hle_pt : ∀ (i j : Fin L.length), i < j → j.val - i.val ≤ L[j] - L[i] := by
    intro i j hij
    obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
    have hstep : ∀ (m : ℕ) (hm : i.val + m < L.length), L[i.val] + m ≤ L[i.val + m] := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hm' : i.val + m < L.length := by omega
        have h1 := ihm hm'
        have h2 : L[i.val + m] < L[i.val + (m + 1)] :=
          hstrict (a := ⟨i.val + m, hm'⟩) (b := ⟨i.val + (m + 1), hm⟩) (by simp)
        omega
    have hstep_k := hstep k (hk ▸ j.isLt)
    have hj_eq : L[i.val + k]'(hk ▸ j.isLt) = L[j] := by congr 1; omega
    have hi_eq : L[i.val]'i.isLt = L[i] := rfl
    rw [hj_eq, hi_eq] at hstep_k
    omega
  have hsum_le : ∀ i : Fin L.length,
      (∑ j : Fin L.length, if i < j then j.val - i.val else 0) ≤
        (∑ j : Fin L.length, if i < j then L[j] - L[i] else 0) := by
    intro i
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hij
    · exact hle_pt i j hij
    · exact le_rfl
  refine ⟨Finset.sum_le_sum fun i _ ↦ hsum_le i, ?_⟩
  constructor
  · intro heq i j hij
    have hi_eq :
        (∑ j' : Fin L.length, if i < j' then j'.val - i.val else 0) =
          (∑ j' : Fin L.length, if i < j' then L[j'] - L[i] else 0) := by
      by_contra hne
      have hlt : (∑ j' : Fin L.length, if i < j' then j'.val - i.val else 0) <
          (∑ j' : Fin L.length, if i < j' then L[j'] - L[i] else 0) :=
        lt_of_le_of_ne (hsum_le i) hne
      have htot := Finset.sum_lt_sum (fun i' _ ↦ hsum_le i') ⟨i, Finset.mem_univ i, hlt⟩
      omega
    by_contra hne
    have hlt : j.val - i.val < L[j] - L[i] := lt_of_le_of_ne (hle_pt i j hij) (Ne.symm hne)
    have htot := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun j' : Fin L.length ↦ if i < j' then j'.val - i.val else 0)
      (g := fun j' : Fin L.length ↦ if i < j' then L[j'] - L[i] else 0)
      (fun j' _ ↦ by
        split_ifs with h'
        · exact hle_pt i j' h'
        · exact le_rfl)
      ⟨j, Finset.mem_univ j, by simp only [hij, ↓reduceIte]; exact hlt⟩
    omega
  · intro hall
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · exact (hall i j hij).symm
    · rfl

private theorem isContiguous_iff_sortedPos {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsContiguous π S ↔
      ∀ (i j : Fin (sortedPos π S).length), i < j →
        (sortedPos π S)[j] - (sortedPos π S)[i] = j.val - i.val := by
  set L := sortedPos π S
  have hL_lt := sortedPos_pairwise_lt π S
  have hL_strict : StrictMono fun i : Fin L.length ↦ L[i] := fun i j hij ↦
    List.pairwise_iff_getElem.mp hL_lt i.val j.val i.isLt j.isLt hij
  have hmem_L : ∀ m : ℕ, m ∈ L ↔ ∃ v ∈ S, (π v).val = m := by
    intro m; simp only [L, sortedPos, Finset.mem_sort, Finset.mem_image]
  constructor
  · intro hcontig i j hij
    have hlen_lt : L[j] < n := by
      obtain ⟨v, _, hv⟩ := (hmem_L L[j]).mp (List.getElem_mem j.isLt)
      rw [← hv]; exact (π v).isLt
    have hstep : ∀ (a : Fin L.length) (b : Fin L.length), a.val + 1 = b.val → L[b] = L[a] + 1 := by
      intro a b hab
      have hab_lt : L[a] < L[b] := hL_strict (Fin.mk_lt_mk.mpr (by omega))
      by_contra hne
      have hmid_lt : L[a] + 1 < L[b] := by omega
      have hmid_n : L[a] + 1 < n := by
        obtain ⟨v, _, hv⟩ := (hmem_L L[b]).mp (List.getElem_mem b.isLt)
        omega
      obtain ⟨va, hva, hva_eq⟩ := (hmem_L L[a]).mp (List.getElem_mem a.isLt)
      obtain ⟨vb, hvb, hvb_eq⟩ := (hmem_L L[b]).mp (List.getElem_mem b.isLt)
      let z : Fin n := π.symm ⟨L[a] + 1, hmid_n⟩
      have hz_in : z ∈ S := by
        refine hcontig va hva vb hvb z ?_ ?_
        · change (π va).val < (π z).val
          simp only [z, Equiv.apply_symm_apply, hva_eq]; omega
        · change (π z).val < (π vb).val
          simp only [z, Equiv.apply_symm_apply, hvb_eq]; omega
      have hmem_mid : L[a] + 1 ∈ L := (hmem_L _).mpr ⟨z, hz_in, by simp [z]⟩
      obtain ⟨c, hc⟩ := List.mem_iff_getElem.mp hmem_mid
      obtain ⟨hc_lt, hc_eq⟩ := hc
      have hca : a < ⟨c, hc_lt⟩ := by
        by_contra hle
        have hmon := hL_strict.monotone (not_lt.mp hle)
        change L[c]'hc_lt ≤ L[a] at hmon
        omega
      have hcb : ⟨c, hc_lt⟩ < b := by
        by_contra hle
        have hmon := hL_strict.monotone (not_lt.mp hle)
        change L[b] ≤ L[c]'hc_lt at hmon
        omega
      have h1 : a.val < c := hca
      have h2 : c < b.val := hcb
      omega
    obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
    have hrec : ∀ m (hm : i.val + m < L.length), L[i.val + m] = L[i.val] + m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hm' : i.val + m < L.length := by omega
        have hs : L[i.val + (m + 1)]'hm = L[i.val + m]'hm' + 1 :=
          hstep ⟨i.val + m, hm'⟩ ⟨i.val + (m + 1), hm⟩ rfl
        have hp := ihm hm'
        omega
    have hrec_k := hrec k (hk ▸ j.isLt)
    have hj_eq : L[i.val + k]'(hk ▸ j.isLt) = L[j] := by congr 1; omega
    have hi_eq : L[i.val]'i.isLt = L[i] := rfl
    rw [hj_eq, hi_eq] at hrec_k
    change L[j] - L[i] = j.val - i.val
    omega
  · intro hall x hx y hy z hxz hzy
    obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp ((hmem_L (π x).val).mpr ⟨x, hx, rfl⟩)
    obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.mem_iff_getElem.mp ((hmem_L (π y).val).mpr ⟨y, hy, rfl⟩)
    have hix_lt_iy : (⟨ix, hix_lt⟩ : Fin L.length) < ⟨iy, hiy_lt⟩ := by
      by_contra hge
      have hmon := hL_strict.monotone (not_lt.mp hge)
      change L[iy]'hiy_lt ≤ L[ix]'hix_lt at hmon
      have hxy : (π x).val < (π y).val := lt_trans hxz hzy
      omega
    have hdiff : L[iy]'hiy_lt - L[ix]'hix_lt = iy - ix :=
      hall ⟨ix, hix_lt⟩ ⟨iy, hiy_lt⟩ hix_lt_iy
    have hxz' : (π x).val < (π z).val := hxz
    have hzy' : (π z).val < (π y).val := hzy
    set k := (π z).val - (π x).val
    have hk_lt : ix + k < L.length := by omega
    have hix_k : (⟨ix, hix_lt⟩ : Fin L.length) < ⟨ix + k, hk_lt⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hdiffk : L[ix + k]'hk_lt - L[ix]'hix_lt = (ix + k) - ix :=
      hall ⟨ix, hix_lt⟩ ⟨ix + k, hk_lt⟩ hix_k
    have hL_eq : L[ix + k]'hk_lt = (π z).val := by
      have : L[ix]'hix_lt < L[ix + k]'hk_lt := hL_strict hix_k
      omega
    obtain ⟨v, hvS, hv_eq⟩ := (hmem_L (π z).val).mp (hL_eq ▸ List.getElem_mem hk_lt)
    have hvz : v = z := π.injective (Fin.ext hv_eq)
    exact hvz ▸ hvS

private def minCliqueCost (s : ℕ) : ℕ :=
  ∑ i : Fin s, ∑ j : Fin s, if i < j then j.val - i.val else 0

private theorem minCliqueCost_eq_of_eq {a b : ℕ} (h : a = b) :
    minCliqueCost a = minCliqueCost b :=
  h ▸ rfl

private theorem clique_component_stretch_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n)) :
    (∑ e ∈ (C.offDiag.image fun p ↦ s(p.1, p.2)),
      Sym2.lift ⟨edgeStretch π, edgeStretch_comm π⟩ e) =
    ∑ i : Fin (sortedPos π C).length, ∑ j : Fin (sortedPos π C).length,
      if i < j then (sortedPos π C)[j] - (sortedPos π C)[i] else 0 := by
  classical
  set L := sortedPos π C
  have hL_lt := sortedPos_pairwise_lt π C
  have hL_strict : StrictMono fun i : Fin L.length ↦ L[i] := fun i j hij ↦
    List.pairwise_iff_getElem.mp hL_lt i.val j.val i.isLt j.isLt hij
  have hmem_L : ∀ m : ℕ, m ∈ L ↔ ∃ v ∈ C, (π v).val = m := by
    intro m; simp only [L, sortedPos, Finset.mem_sort, Finset.mem_image]
  have hstep1 :
      (∑ e ∈ (C.offDiag.image fun p ↦ s(p.1, p.2)),
        Sym2.lift ⟨edgeStretch π, edgeStretch_comm π⟩ e) =
      ∑ p ∈ (C ×ˢ C).filter (fun p ↦ π p.1 < π p.2), ((π p.2).val - (π p.1).val) := by
    symm
    refine Finset.sum_nbij (fun p ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr ⟨hp.1.1, hp.1.2, ?_⟩, rfl⟩
      intro heq; rw [heq] at hp; exact lt_irrefl _ hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at hp₁; exact lt_irrefl _ (lt_trans hp₁.2 hp₂.2)
    · intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_offDiag] at huv
      rcases lt_or_gt_of_ne (fun h ↦ huv.2.2 (π.injective h)) with hlt | hgt
      · exact ⟨(u, v), by simp [huv.1, huv.2.1, hlt], rfl⟩
      · exact ⟨(v, u), by simp [huv.1, huv.2.1, hgt], Sym2.eq_swap⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact (edgeStretch_eq_sub_of_lt π hp.2).symm
  rw [hstep1]
  have hstep2 :
      (∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then L[j] - L[i] else 0) =
      ∑ ij ∈ (Finset.univ : Finset (Fin L.length × Fin L.length)).filter (fun ij ↦ ij.1 < ij.2),
        (L[ij.2] - L[ij.1]) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hstep2]
  symm
  have hv_of_idx : ∀ i : Fin L.length, ∃ v ∈ C, (π v).val = L[i] := fun i ↦
    (hmem_L L[i]).mp (List.getElem_mem i.isLt)
  let getV : Fin L.length → Fin n := fun i ↦ (hv_of_idx i).choose
  have hgetV_mem : ∀ i, getV i ∈ C := fun i ↦ (hv_of_idx i).choose_spec.1
  have hgetV_val : ∀ i, (π (getV i)).val = L[i] := fun i ↦ (hv_of_idx i).choose_spec.2
  refine Finset.sum_nbij (fun ij ↦ (getV ij.1, getV ij.2)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hij ⊢
    refine ⟨⟨hgetV_mem ij.1, hgetV_mem ij.2⟩, ?_⟩
    change (π (getV ij.1)).val < (π (getV ij.2)).val
    rw [hgetV_val, hgetV_val]
    exact hL_strict hij
  · intro ij₁ _ ij₂ _ heq
    rw [Prod.mk.injEq] at heq
    have h1 : L[ij₁.1] = L[ij₂.1] := by rw [← hgetV_val, ← hgetV_val, heq.1]
    have h2 : L[ij₁.2] = L[ij₂.2] := by rw [← hgetV_val, ← hgetV_val, heq.2]
    exact Prod.ext (hL_strict.injective h1) (hL_strict.injective h2)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨i1, hi1_lt, hi1_eq⟩ :=
      List.mem_iff_getElem.mp ((hmem_L (π p.1).val).mpr ⟨p.1, hp.1.1, rfl⟩)
    obtain ⟨i2, hi2_lt, hi2_eq⟩ :=
      List.mem_iff_getElem.mp ((hmem_L (π p.2).val).mpr ⟨p.2, hp.1.2, rfl⟩)
    refine ⟨(⟨i1, hi1_lt⟩, ⟨i2, hi2_lt⟩), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hmon := hL_strict.monotone (not_lt.mp hge)
      change L[i2]'hi2_lt ≤ L[i1]'hi1_lt at hmon
      have hlt : (π p.1).val < (π p.2).val := hp.2
      omega
    · refine Prod.ext (π.injective (Fin.ext ?_)) (π.injective (Fin.ext ?_))
      · rw [hgetV_val]; exact hi1_eq
      · rw [hgetV_val]; exact hi2_eq
  · intro ij _
    simp only [hgetV_val]

/-- Every clique graph admits a permutation in which every connected component is contiguous. -/
theorem exists_contiguous_perm_of_components {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ C ∈ components G, IsContiguous π C := by
  classical
  let l : List (Fin n) := (components G).toList.flatMap Finset.toList
  have hl : IsArrangement l := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun C _ ↦ Finset.nodup_toList C, ?_⟩
      refine (Finset.nodup_toList (components G)).imp_of_mem ?_
      intro C₁ C₂ h₁ h₂ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      exact Finset.disjoint_left.mp
        (disjoint_of_mem_components (Finset.mem_toList.mp h₁) (Finset.mem_toList.mp h₂) hne)
        (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    · rw [List.mem_flatMap]
      exact ⟨compFinset G x, Finset.mem_toList.mpr (compFinset_mem_components G x),
        Finset.mem_toList.mpr (self_mem_compFinset G x)⟩
  refine ⟨listToPerm l hl, fun C hC ↦ ?_⟩
  have hC_mem : C ∈ (components G).toList := Finset.mem_toList.mpr hC
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hC_mem
  have hflat : l = pre.flatMap Finset.toList ++ C.toList ++ suf.flatMap Finset.toList := by
    simp only [l, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  intro x hx y hy z hxz hzy
  have hxz' : l.idxOf x < l.idxOf z := by simpa only [Fin.lt_def, listToPerm_apply_val] using hxz
  have hzy' : l.idxOf z < l.idxOf y := by simpa only [Fin.lt_def, listToPerm_apply_val] using hzy
  have hnd := hl.1
  rw [hflat] at hnd
  have hdisj_pre : ∀ w ∈ C, w ∉ pre.flatMap Finset.toList := by
    intro w hw hwp
    rw [List.mem_flatMap] at hwp
    obtain ⟨C', hC'p, hwC'⟩ := hwp
    have hC'_mem : C' ∈ (components G).toList := by rw [hsplit]; simp [hC'p]
    have hne : C' ≠ C := by
      have hnd_comp := Finset.nodup_toList (components G)
      rw [hsplit, List.nodup_append] at hnd_comp
      intro heq
      exact hnd_comp.2.2 C' hC'p C (List.mem_cons_self ..) heq
    exact Finset.disjoint_left.mp
      (disjoint_of_mem_components (Finset.mem_toList.mp hC'_mem) hC hne)
      (Finset.mem_toList.mp hwC') hw
  set A := pre.flatMap Finset.toList
  set B := C.toList
  have hix_ge : A.length ≤ l.idxOf x := by
    rw [hflat, List.append_assoc, List.idxOf_append_of_notMem (hdisj_pre x hx)]
    omega
  have hiy_lt : l.idxOf y < A.length + B.length := by
    rw [hflat, List.append_assoc, List.idxOf_append_of_notMem (hdisj_pre y hy),
      List.idxOf_append_of_mem (Finset.mem_toList.mpr hy)]
    have hyB : C.toList.idxOf y < C.toList.length :=
      List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hy)
    change A.length + C.toList.idxOf y < A.length + C.toList.length
    omega
  have hiz_ge : A.length ≤ l.idxOf z := by omega
  have hiz_lt : l.idxOf z < A.length + B.length := by omega
  have hget : l[l.idxOf z]'(List.idxOf_lt_length_of_mem (hl.2 z)) = z :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (hl.2 z))
  have hz_in_B : z ∈ B := by
    have hget2 : (A ++ B ++ suf.flatMap Finset.toList)[l.idxOf z]'(hflat ▸
        List.idxOf_lt_length_of_mem (hl.2 z)) = z := by
      simpa only [← hflat] using hget
    rw [List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_right hiz_ge] at hget2
    rw [← hget2]
    exact List.getElem_mem _
  exact Finset.mem_toList.mp hz_in_B

/-- **MinLA characterization for clique graphs**: a permutation `π` is a MinLA of a collection of
disjoint cliques `G` if and only if every connected component of `G` forms a contiguous block
in `π`. -/
theorem isMinLA_cliqueGraph_iff {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsCliqueGraph G)
    (π : Equiv.Perm (Fin n)) :
    IsMinLA G π ↔ ∀ C ∈ components G, IsContiguous π C := by
  classical
  have hedge_eq : G.edgeFinset =
      (components G).biUnion (fun C ↦ C.offDiag.image fun p ↦ s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_offDiag]
      constructor
      · intro huv
        refine ⟨compFinset G u, compFinset_mem_components G u, (u, v),
          ⟨self_mem_compFinset G u, mem_compFinset.mpr huv.reachable, huv.ne⟩, rfl⟩
      · rintro ⟨C, hC, ⟨a, b⟩, ⟨ha, hb, hab⟩, heq⟩
        have hreach : G.Reachable a b := by
          obtain ⟨w, rfl⟩ := mem_components_iff.mp hC
          exact (mem_compFinset.mp ha).symm.trans (mem_compFinset.mp hb)
        have hadj : G.Adj a b := hG a b hreach hab
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
  have hdisj_edges : Set.PairwiseDisjoint (components G : Set (Finset (Fin n)))
      (fun C ↦ C.offDiag.image fun p ↦ s(p.1, p.2)) := by
    intro C₁ h₁ C₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp he₂
    rw [Finset.mem_offDiag] at hab hcd
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp (disjoint_of_mem_components h₁ h₂ hne) hab.1 hcd.1
    · exact Finset.disjoint_left.mp (disjoint_of_mem_components h₁ h₂ hne) hab.1 hcd.2.1
  have hcost_eq : ∀ σ : Equiv.Perm (Fin n),
      laCost G σ = ∑ C ∈ components G,
        ∑ i : Fin (sortedPos σ C).length, ∑ j : Fin (sortedPos σ C).length,
          if i < j then (sortedPos σ C)[j] - (sortedPos σ C)[i] else 0 := by
    intro σ
    rw [laCost, hedge_eq, Finset.sum_biUnion hdisj_edges]
    exact Finset.sum_congr rfl fun C _ ↦ clique_component_stretch_eq σ C
  have hmin_le : ∀ σ : Equiv.Perm (Fin n),
      ∑ C ∈ components G, minCliqueCost C.card ≤ laCost G σ := by
    intro σ
    rw [hcost_eq σ]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    have hge := (sum_diff_ge_consecutive (sortedPos σ C) (sortedPos_pairwise_lt σ C)).1
    exact (minCliqueCost_eq_of_eq (sortedPos_length σ C).symm) ▸ hge
  have hmin_eq_iff : ∀ σ : Equiv.Perm (Fin n),
      laCost G σ = ∑ C ∈ components G, minCliqueCost C.card ↔
        ∀ C ∈ components G, IsContiguous σ C := by
    intro σ
    rw [hcost_eq σ]
    constructor
    · intro heq C hC
      rw [isContiguous_iff_sortedPos]
      have hterm_ge : ∀ D ∈ components G,
          minCliqueCost (sortedPos σ D).length ≤
          (∑ i : Fin (sortedPos σ D).length, ∑ j : Fin (sortedPos σ D).length,
            if i < j then (sortedPos σ D)[j] - (sortedPos σ D)[i] else 0) :=
        fun D _ ↦ (sum_diff_ge_consecutive _ (sortedPos_pairwise_lt σ D)).1
      have hmin_rew : ∑ D ∈ components G, minCliqueCost D.card =
          ∑ D ∈ components G, minCliqueCost (sortedPos σ D).length :=
        Finset.sum_congr rfl fun D _ ↦ minCliqueCost_eq_of_eq (sortedPos_length σ D).symm
      rw [hmin_rew] at heq
      have hC_eq :
          minCliqueCost (sortedPos σ C).length =
          (∑ i : Fin (sortedPos σ C).length, ∑ j : Fin (sortedPos σ C).length,
            if i < j then (sortedPos σ C)[j] - (sortedPos σ C)[i] else 0) := by
        by_contra hne
        have hlt := lt_of_le_of_ne (hterm_ge C hC) hne
        have hsum_lt := Finset.sum_lt_sum hterm_ge ⟨C, hC, hlt⟩
        omega
      exact (sum_diff_ge_consecutive _ (sortedPos_pairwise_lt σ C)).2.mp hC_eq
    · intro hcontig
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hC_eq := (sum_diff_ge_consecutive _ (sortedPos_pairwise_lt σ C)).2.mpr
        ((isContiguous_iff_sortedPos σ C).mp (hcontig C hC))
      rw [← hC_eq]
      exact minCliqueCost_eq_of_eq (sortedPos_length σ C)
  obtain ⟨π₀, hπ₀⟩ := exists_contiguous_perm_of_components G
  have hπ₀_cost : laCost G π₀ = ∑ C ∈ components G, minCliqueCost C.card :=
    (hmin_eq_iff π₀).mpr hπ₀
  constructor
  · intro hmin
    have hle1 := hmin π₀
    have hle2 := hmin_le π
    exact (hmin_eq_iff π).mp (le_antisymm (hle1.trans_eq hπ₀_cost) hle2)
  · intro hcontig σ
    rw [(hmin_eq_iff π).mpr hcontig]
    exact hmin_le σ


end Papers.arxiv_2405_15963

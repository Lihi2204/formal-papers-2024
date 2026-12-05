module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.Defs
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Interval suffix sums, compressed Euler tours, and Word-RAM range fill

This module establishes the pure combinatorial reduction from deepest-active-ancestor queries on a
rooted tree with marked top-nodes (`K ≤ min(|T|, n)`) to rightmost-positive-suffix queries on a
signed `{-1, 0, +1}` bracket array of length `2 * K`, together with the reusable Word-RAM range
fill subroutine `fillRangeProg`.

## Main definitions

- `Papers.arxiv_2406_03632.intervalSum`, `Papers.arxiv_2406_03632.intervalMaxSuff`: half-open
  interval sums and nonnegative maximum suffix sums.
- `Papers.arxiv_2406_03632.CompressedEulerTour`: compressed Euler tour over marked tree nodes.
- `Papers.arxiv_2406_03632.CompressedEulerTour.bracketVal`: signed `{-1, 0, +1}` bracket array.
- `Papers.arxiv_2406_03632.fillRangeProg`: Word-RAM contiguous array fill routine.

## Main results

- `Papers.arxiv_2406_03632.intervalMaxSuff_split`: exact combine identity for maximum suffix sums.
- `Papers.arxiv_2406_03632.CompressedEulerTour.suffixSum_le_zero_of_no_active_ancestor`:
  nonpositivity of all suffixes when no ancestor is active.
- `Papers.arxiv_2406_03632.CompressedEulerTour.deepest_active_ancestor_spec`: unique
  characterization of the deepest active ancestor as the rightmost positive suffix index.
- `Papers.arxiv_2406_03632.fillRangeProg_realizes`,
  `Papers.arxiv_2406_03632.fillRangeProg_mem_eq`: exact-basis realization and functional spec
  for `fillRangeProg`.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ## Interval sums and maximum suffixes -/

/-- Sum of `A j` over the half-open interval `j ∈ [l, r)`. -/
def intervalSum (A : ℕ → ℤ) (l r : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico l r, A j

/-- Nonnegative maximum suffix sum over `[l, r)` (including the empty suffix at `p = r`). -/
def intervalMaxSuff (A : ℕ → ℤ) (l r : ℕ) : ℕ :=
  ((Finset.Icc l r).image (fun p ↦ (intervalSum A p r).toNat)).sup id

theorem intervalSum_self (A : ℕ → ℤ) (l : ℕ) : intervalSum A l l = 0 := by
  simp [intervalSum]

theorem intervalSum_succ (A : ℕ → ℤ) (l : ℕ) : intervalSum A l (l + 1) = A l := by
  simp [intervalSum]

theorem intervalSum_add_intervalSum (A : ℕ → ℤ) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    intervalSum A l m + intervalSum A m r = intervalSum A l r := by
  simp only [intervalSum]
  exact Finset.sum_Ico_consecutive A hlm hmr

theorem intervalSum_bounds {A : ℕ → ℤ} {P : ℕ} (l r : ℕ)
    (hA : ∀ i < P, -1 ≤ A i ∧ A i ≤ 1) (hrP : r ≤ P) :
    -((r - l : ℕ) : ℤ) ≤ intervalSum A l r ∧ intervalSum A l r ≤ ((r - l : ℕ) : ℤ) := by
  have h1 : ∀ j ∈ Finset.Ico l r, (-1 : ℤ) ≤ A j := fun j hj ↦
    (hA j (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hrP)).1
  have h2 : ∀ j ∈ Finset.Ico l r, A j ≤ (1 : ℤ) := fun j hj ↦
    (hA j (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hrP)).2
  have hlo : ∑ _j ∈ Finset.Ico l r, (-1 : ℤ) ≤ intervalSum A l r := Finset.sum_le_sum h1
  have hhi : intervalSum A l r ≤ ∑ _j ∈ Finset.Ico l r, (1 : ℤ) := Finset.sum_le_sum h2
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem intervalSum_le_intervalMaxSuff (A : ℕ → ℤ) {l p r : ℕ} (hlp : l ≤ p) (hpr : p ≤ r) :
    intervalSum A p r ≤ (intervalMaxSuff A l r : ℤ) := by
  have hmem : (intervalSum A p r).toNat ∈
      (Finset.Icc l r).image (fun x ↦ (intervalSum A x r).toNat) :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlp, hpr⟩)
  have hle : (intervalSum A p r).toNat ≤ intervalMaxSuff A l r :=
    Finset.le_sup (f := id) hmem
  omega

theorem exists_intervalSum_eq_intervalMaxSuff (A : ℕ → ℤ) {l r : ℕ} (hlr : l ≤ r) :
    ∃ p ∈ Finset.Icc l r, intervalSum A p r = (intervalMaxSuff A l r : ℤ) := by
  have hne : ((Finset.Icc l r).image (fun x ↦ (intervalSum A x r).toNat)).Nonempty :=
    ⟨(intervalSum A r r).toNat, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩)⟩
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hm_mem
  have hsup : intervalMaxSuff A l r = (intervalSum A p r).toNat := by
    simpa [intervalMaxSuff] using hm_eq
  by_cases hpos : 0 < (intervalSum A p r).toNat
  · exact ⟨p, hp_mem, by rw [hsup]; omega⟩
  · have hzero : intervalMaxSuff A l r = 0 := by omega
    exact ⟨r, Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩, by rw [intervalSum_self, hzero]; rfl⟩

theorem intervalMaxSuff_le_sub {A : ℕ → ℤ} {P l r : ℕ}
    (hA : ∀ i < P, -1 ≤ A i ∧ A i ≤ 1) (hlr : l ≤ r) (hrP : r ≤ P) :
    intervalMaxSuff A l r ≤ r - l := by
  obtain ⟨p, hp, hpeq⟩ := exists_intervalSum_eq_intervalMaxSuff A hlr
  obtain ⟨_, hpr⟩ := Finset.mem_Icc.mp hp
  have hb := (intervalSum_bounds p r hA hrP).2
  omega

theorem intervalMaxSuff_succ (A : ℕ → ℤ) (l : ℕ) :
    intervalMaxSuff A l (l + 1) = (A l).toNat := by
  have h1 : intervalMaxSuff A l (l + 1) ≤ (A l).toNat := by
    obtain ⟨p, hp, hpeq⟩ := exists_intervalSum_eq_intervalMaxSuff A (Nat.le_succ l)
    obtain ⟨hlp, hpr⟩ := Finset.mem_Icc.mp hp
    have hcases : p = l ∨ p = l + 1 := by omega
    rcases hcases with rfl | rfl
    · rw [intervalSum_succ] at hpeq
      rw [hpeq, Int.toNat_natCast]
    · rw [intervalSum_self] at hpeq
      have h0 : intervalMaxSuff A l (l + 1) = 0 := Int.ofNat_eq_zero.mp hpeq.symm
      omega
  have h2 : (A l).toNat ≤ intervalMaxSuff A l (l + 1) := by
    have hle := intervalSum_le_intervalMaxSuff A (l := l) (p := l) (r := l + 1)
      le_rfl (Nat.le_succ l)
    rw [intervalSum_succ] at hle
    omega
  omega

theorem intervalMaxSuff_split (A : ℕ → ℤ) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    intervalMaxSuff A l r =
      max (intervalMaxSuff A m r) (((intervalMaxSuff A l m : ℤ) + intervalSum A m r).toNat) := by
  apply le_antisymm
  · obtain ⟨p, hp, hpeq⟩ := exists_intervalSum_eq_intervalMaxSuff A (le_trans hlm hmr)
    obtain ⟨hlp, hpr⟩ := Finset.mem_Icc.mp hp
    by_cases hpm : m ≤ p
    · have hle := intervalSum_le_intervalMaxSuff A hpm hpr
      exact le_trans (by omega) (le_max_left _ _)
    · have hpm' : p ≤ m := by omega
      have hsplit := intervalSum_add_intervalSum A hpm' hmr
      have hle := intervalSum_le_intervalMaxSuff A hlp hpm'
      exact le_trans (by omega) (le_max_right _ _)
  · apply max_le
    · obtain ⟨p, hp, hpeq⟩ := exists_intervalSum_eq_intervalMaxSuff A hmr
      obtain ⟨hmp, hpr⟩ := Finset.mem_Icc.mp hp
      have hle := intervalSum_le_intervalMaxSuff A (le_trans hlm hmp) hpr
      omega
    · obtain ⟨p, hp, hpeq⟩ := exists_intervalSum_eq_intervalMaxSuff A hlm
      obtain ⟨hlp, hpm⟩ := Finset.mem_Icc.mp hp
      have hsplit := intervalSum_add_intervalSum A hpm hmr
      have hle := intervalSum_le_intervalMaxSuff A hlp (le_trans hpm hmr)
      omega

theorem intervalMaxSuff_zero (l r : ℕ) (hlr : l ≤ r) :
    intervalMaxSuff (fun _ ↦ 0) l r = 0 := by
  obtain ⟨p, _, hpeq⟩ := exists_intervalSum_eq_intervalMaxSuff (fun _ ↦ 0) hlr
  simp only [intervalSum, Finset.sum_const_zero] at hpeq
  omega

theorem intervalSum_congr {A B : ℕ → ℤ} {l r : ℕ}
    (h : ∀ j, l ≤ j → j < r → A j = B j) :
    intervalSum A l r = intervalSum B l r :=
  Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2

theorem intervalMaxSuff_congr {A B : ℕ → ℤ} {l r : ℕ}
    (h : ∀ j, l ≤ j → j < r → A j = B j) :
    intervalMaxSuff A l r = intervalMaxSuff B l r := by
  unfold intervalMaxSuff
  congr 1
  refine Finset.image_congr fun p hp ↦ ?_
  have h1 := (Finset.mem_Icc.mp hp).1
  rw [intervalSum_congr (fun j hj1 hj2 ↦ h j (le_trans h1 hj1) hj2)]

theorem intervalSum_zero (l r : ℕ) : intervalSum (fun _ ↦ 0) l r = 0 := by
  simp [intervalSum]

/-! ## Compressed Euler tour bracket correspondence -/

/-- A compressed Euler tour on a finite rooted tree `(T, root)` with a subset of marked nodes
`isTop : U → Bool`. Entry/exit times `tin, tout < 2 * K` are assigned only to marked nodes,
while every node `b` gets a query position `qPos b ≤ 2 * K`. -/
structure CompressedEulerTour {U : Type*} (T : SimpleGraph U) (root : U)
    (hT : T.IsTree) (isTop : U → Bool) where
  /-- Number of marked nodes (`isTop u = true`). -/
  K : ℕ
  /-- Entry timestamp `tin u < 2 * K` for marked nodes. -/
  tin : U → ℕ
  /-- Exit timestamp `tout u < 2 * K` for marked nodes. -/
  tout : U → ℕ
  /-- Query position `qPos b ≤ 2 * K` for all nodes. -/
  qPos : U → ℕ
  tin_lt : ∀ u, isTop u = true → tin u < 2 * K
  tout_lt : ∀ u, isTop u = true → tout u < 2 * K
  tin_lt_tout : ∀ u, isTop u = true → tin u < tout u
  tin_inj : ∀ u₁ u₂, isTop u₁ = true → isTop u₂ = true → tin u₁ = tin u₂ → u₁ = u₂
  tout_inj : ∀ u₁ u₂, isTop u₁ = true → isTop u₂ = true → tout u₁ = tout u₂ → u₁ = u₂
  tin_ne_tout : ∀ u₁ u₂, isTop u₁ = true → isTop u₂ = true → tin u₁ ≠ tout u₂
  nested : ∀ u₁ u₂, isTop u₁ = true → isTop u₂ = true →
    (hT.IsAncestor root u₁ u₂ ↔ tin u₁ ≤ tin u₂ ∧ tout u₂ ≤ tout u₁)
  disjoint_intervals : ∀ u₁ u₂, isTop u₁ = true → isTop u₂ = true →
    ¬hT.IsAncestor root u₁ u₂ → ¬hT.IsAncestor root u₂ u₁ →
    tout u₁ < tin u₂ ∨ tout u₂ < tin u₁
  qPos_le : ∀ b, qPos b ≤ 2 * K
  isAncestor_iff_qPos : ∀ u b, isTop u = true →
    (hT.IsAncestor root u b ↔ tin u < qPos b ∧ qPos b ≤ tout u)

namespace CompressedEulerTour

variable {U : Type*} {T : SimpleGraph U} {root : U} {hT : T.IsTree} {isTop : U → Bool}

/-- Signed bracket array `A : ℕ → ℤ` associated with an active subset of marked nodes:
`+1` at `tin u`, `-1` at `tout u` for each active marked node `u`, and `0` elsewhere. -/
noncomputable def bracketVal (E : CompressedEulerTour T root hT isTop) (active : U → Bool)
    (j : ℕ) : ℤ := by
  classical
  exact if ∃ u, isTop u = true ∧ active u = true ∧ E.tin u = j then 1
    else if ∃ u, isTop u = true ∧ active u = true ∧ E.tout u = j then -1
    else 0

theorem bracketVal_bounds (E : CompressedEulerTour T root hT isTop) (active : U → Bool) (j : ℕ) :
    -1 ≤ E.bracketVal active j ∧ E.bracketVal active j ≤ 1 := by
  unfold bracketVal
  split_ifs <;> omega

theorem bracketVal_eq_sum [Fintype U]
    (E : CompressedEulerTour T root hT isTop) (active : U → Bool) (j : ℕ) :
    E.bracketVal active j =
      ∑ u : U, if isTop u = true ∧ active u = true then
        (if E.tin u = j then (1 : ℤ) else 0) + (if E.tout u = j then (-1 : ℤ) else 0)
      else 0 := by
  classical
  have h1 : (∑ u : U, if isTop u = true ∧ active u = true then
      if E.tin u = j then (1 : ℤ) else 0 else 0) =
      if ∃ u, isTop u = true ∧ active u = true ∧ E.tin u = j then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨u₀, ht₀, ha₀, htin₀⟩ := hex
      rw [Finset.sum_eq_single u₀]
      · simp [ht₀, ha₀, htin₀]
      · intro u _ hne
        split_ifs with h1 h2
        · exact (hne (E.tin_inj u u₀ h1.1 ht₀ (h2.trans htin₀.symm))).elim
        · rfl
        · rfl
      · intro h; exact (h (Finset.mem_univ u₀)).elim
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with h1 h2
      · exact (hex ⟨u, h1.1, h1.2, h2⟩).elim
      · rfl
      · rfl
  have h2 : (∑ u : U, if isTop u = true ∧ active u = true then
      if E.tout u = j then (-1 : ℤ) else 0 else 0) =
      if ∃ u, isTop u = true ∧ active u = true ∧ E.tout u = j then -1 else 0 := by
    split_ifs with hex
    · obtain ⟨u₀, ht₀, ha₀, htout₀⟩ := hex
      rw [Finset.sum_eq_single u₀]
      · simp [ht₀, ha₀, htout₀]
      · intro u _ hne
        split_ifs with h1 h2
        · exact (hne (E.tout_inj u u₀ h1.1 ht₀ (h2.trans htout₀.symm))).elim
        · rfl
        · rfl
      · intro h; exact (h (Finset.mem_univ u₀)).elim
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with h1 h2
      · exact (hex ⟨u, h1.1, h1.2, h2⟩).elim
      · rfl
      · rfl
  have hsum : (∑ u : U, if isTop u = true ∧ active u = true then
      (if E.tin u = j then (1 : ℤ) else 0) + (if E.tout u = j then (-1 : ℤ) else 0) else 0) =
      (∑ u : U, if isTop u = true ∧ active u = true then
        if E.tin u = j then (1 : ℤ) else 0 else 0) +
      (∑ u : U, if isTop u = true ∧ active u = true then
        if E.tout u = j then (-1 : ℤ) else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> omega
  rw [hsum, h1, h2]
  unfold bracketVal
  split_ifs with ha hb
  · obtain ⟨u₁, ht₁, _, htin₁⟩ := ha
    obtain ⟨u₂, ht₂, _, htout₂⟩ := hb
    exact (E.tin_ne_tout u₁ u₂ ht₁ ht₂ (htin₁.trans htout₂.symm)).elim
  · omega
  · omega
  · omega

/-- Exact per-node decomposition of any suffix sum `∑_{j=p}^{qPos b - 1} bracketVal active j`. -/
theorem intervalSum_bracketVal [Fintype U]
    (E : CompressedEulerTour T root hT isTop) (active : U → Bool) (b : U) (p : ℕ) :
    intervalSum (E.bracketVal active) p (E.qPos b) =
      ∑ u : U, if isTop u = true ∧ active u = true then
        (if p ≤ E.tin u ∧ E.tin u < E.qPos b then (1 : ℤ) else 0) +
        (if p ≤ E.tout u ∧ E.tout u < E.qPos b then (-1 : ℤ) else 0)
      else 0 := by
  classical
  simp only [intervalSum]
  conv_lhs =>
    arg 2; ext j; rw [E.bracketVal_eq_sum active j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hua : isTop u = true ∧ active u = true
  · simp only [hua, and_self, ↓reduceIte, Finset.sum_add_distrib]
    have htin : (∑ j ∈ Finset.Ico p (E.qPos b), if E.tin u = j then (1 : ℤ) else 0) =
        if p ≤ E.tin u ∧ E.tin u < E.qPos b then 1 else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_Ico]
    have htout : (∑ j ∈ Finset.Ico p (E.qPos b), if E.tout u = j then (-1 : ℤ) else 0) =
        if p ≤ E.tout u ∧ E.tout u < E.qPos b then -1 else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_Ico]
    rw [htin, htout]
  · simp [hua]

/-- If `b` has no active marked ancestor, every suffix sum ending at `qPos b` is `≤ 0`. -/
theorem suffixSum_le_zero_of_no_active_ancestor [Finite U]
    (E : CompressedEulerTour T root hT isTop) (active : U → Bool) (b : U)
    (hnone : ∀ u, isTop u = true → active u = true → ¬hT.IsAncestor root u b)
    (p : ℕ) :
    intervalSum (E.bracketVal active) p (E.qPos b) ≤ 0 := by
  have : Fintype U := Fintype.ofFinite U
  rw [E.intervalSum_bracketVal active b p]
  refine Finset.sum_nonpos fun u _ ↦ ?_
  split_ifs with hua h1 h2 h2
  · omega
  · have hanc : hT.IsAncestor root u b := by
      rw [E.isAncestor_iff_qPos u b hua.1]
      have hlt := E.tin_lt_tout u hua.1
      omega
    exact (hnone u hua.1 hua.2 hanc).elim
  · omega
  · omega
  · omega

/-- **Deepest active ancestor characterization**: If `u*` is the deepest active marked ancestor
of `b`, then `tin u*` is the UNIQUE largest index `p < qPos b` with strictly positive suffix sum
`intervalSum (E.bracketVal active) p (E.qPos b) > 0` (and in fact that suffix sum equals `1`). -/
theorem deepest_active_ancestor_spec [Finite U]
    (E : CompressedEulerTour T root hT isTop) (active : U → Bool) (b uStar : U)
    (htStar : isTop uStar = true) (haStar : active uStar = true)
    (hancStar : hT.IsAncestor root uStar b)
    (hdeep : ∀ u, isTop u = true → active u = true → hT.IsAncestor root u b →
      hT.IsAncestor root u uStar) :
    E.tin uStar < E.qPos b ∧
    intervalSum (E.bracketVal active) (E.tin uStar) (E.qPos b) = 1 ∧
    (∀ p, E.tin uStar < p → p < E.qPos b →
      intervalSum (E.bracketVal active) p (E.qPos b) ≤ 0) := by
  have : Fintype U := Fintype.ofFinite U
  have hqStar := (E.isAncestor_iff_qPos uStar b htStar).mp hancStar
  refine ⟨hqStar.1, ?_, ?_⟩
  · rw [E.intervalSum_bracketVal active b (E.tin uStar)]
    rw [Finset.sum_eq_single uStar]
    · simp only [htStar, haStar, and_self, ↓reduceIte, le_rfl, hqStar.1]
      have hnot : ¬(E.tin uStar ≤ E.tout uStar ∧ E.tout uStar < E.qPos b) := by omega
      simp [hnot]
    · intro u _ hne
      split_ifs with hua h1 h2 h2
      · omega
      · have hlt_u := E.tin_lt_tout u hua.1
        have hanc_u : hT.IsAncestor root u b :=
          (E.isAncestor_iff_qPos u b hua.1).mpr ⟨h1.2, by omega⟩
        have hu_le : hT.IsAncestor root u uStar := hdeep u hua.1 hua.2 hanc_u
        have htin_le := ((E.nested u uStar hua.1 htStar).mp hu_le).1
        exact (hne (E.tin_inj u uStar hua.1 htStar (by omega))).elim
      · have hlt_u := E.tin_lt_tout u hua.1
        have htin_lt : E.tin u < E.tin uStar := by omega
        by_cases h12 : hT.IsAncestor root u uStar
        · have htout_ge := ((E.nested u uStar hua.1 htStar).mp h12).2
          omega
        · by_cases h21 : hT.IsAncestor root uStar u
          · have htin_ge := ((E.nested uStar u htStar hua.1).mp h21).1
            omega
          · rcases E.disjoint_intervals u uStar hua.1 htStar h12 h21 with hdis | hdis <;> omega
      · omega
      · omega
    · intro h; exact (h (Finset.mem_univ uStar)).elim
  · intro p hp1 hp2
    rw [E.intervalSum_bracketVal active b p]
    refine Finset.sum_nonpos fun u _ ↦ ?_
    split_ifs with hua h1 h2 h2
    · omega
    · have hlt_u := E.tin_lt_tout u hua.1
      have hanc_u : hT.IsAncestor root u b :=
        (E.isAncestor_iff_qPos u b hua.1).mpr ⟨h1.2, by omega⟩
      have hu_le := hdeep u hua.1 hua.2 hanc_u
      have htin_le := ((E.nested u uStar hua.1 htStar).mp hu_le).1
      omega
    · omega
    · omega
    · omega

/-- Updating `active` at a single marked node `u` updates `bracketVal` at `tin u` and `tout u`. -/
theorem bracketVal_update_active (E : CompressedEulerTour T root hT isTop) (active : U → Bool)
    {u : U} (hu : isTop u = true) (b : Bool) [DecidableEq U] :
    E.bracketVal (Function.update active u b) =
      Function.update (Function.update (E.bracketVal active) (E.tin u) (if b then 1 else 0))
        (E.tout u) (if b then -1 else 0) := by
  classical
  ext j
  have htin_ne : E.tin u ≠ E.tout u := ne_of_lt (E.tin_lt_tout u hu)
  by_cases hj2 : j = E.tout u
  · subst hj2
    rw [Function.update_self]
    unfold bracketVal
    have hno_tin : ¬∃ x, isTop x = true ∧ Function.update active u b x = true ∧
        E.tin x = E.tout u := by
      rintro ⟨x, hx, _, hEq⟩
      exact E.tin_ne_tout x u hx hu hEq
    rw [ite_eq_right_iff.mpr (fun h ↦ (hno_tin h).elim)]
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte]
      rw [ite_eq_left_iff.mpr]
      intro hno
      exact (hno ⟨u, hu, by simp, rfl⟩).elim
    · have hbf : b = false := by cases b <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr]
      rintro ⟨x, hx, hact, hEq⟩
      have hxu : x = u := E.tout_inj x u hx hu hEq
      subst hxu
      simp at hact
  · rw [Function.update_of_ne hj2]
    by_cases hj1 : j = E.tin u
    · subst hj1
      rw [Function.update_self]
      unfold bracketVal
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte]
        rw [ite_eq_left_iff.mpr]
        intro hno
        exact (hno ⟨u, hu, by simp, rfl⟩).elim
      · have hbf : b = false := by cases b <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hno1 : ¬∃ x, isTop x = true ∧ Function.update active u false x = true ∧
            E.tin x = E.tin u := by
          rintro ⟨x, hx, hact, hEq⟩
          have hxu : x = u := E.tin_inj x u hx hu hEq
          subst hxu; simp at hact
        have hno2 : ¬∃ x, isTop x = true ∧ Function.update active u false x = true ∧
            E.tout x = E.tin u := by
          rintro ⟨x, hx, _, hEq⟩
          exact E.tin_ne_tout u x hu hx hEq.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ (hno1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hno2 h).elim)]
    · rw [Function.update_of_ne hj1]
      unfold bracketVal
      have hiff1 : (∃ x, isTop x = true ∧ Function.update active u b x = true ∧ E.tin x = j) ↔
          (∃ x, isTop x = true ∧ active x = true ∧ E.tin x = j) := by
        constructor <;> rintro ⟨x, hx, hact, hEq⟩
        · have hne : x ≠ u := fun h ↦ hj1 (h ▸ hEq.symm)
          rw [Function.update_of_ne hne] at hact
          exact ⟨x, hx, hact, hEq⟩
        · have hne : x ≠ u := fun h ↦ hj1 (h ▸ hEq.symm)
          exact ⟨x, hx, by rwa [Function.update_of_ne hne], hEq⟩
      have hiff2 : (∃ x, isTop x = true ∧ Function.update active u b x = true ∧ E.tout x = j) ↔
          (∃ x, isTop x = true ∧ active x = true ∧ E.tout x = j) := by
        constructor <;> rintro ⟨x, hx, hact, hEq⟩
        · have hne : x ≠ u := fun h ↦ hj2 (h ▸ hEq.symm)
          rw [Function.update_of_ne hne] at hact
          exact ⟨x, hx, hact, hEq⟩
        · have hne : x ≠ u := fun h ↦ hj2 (h ▸ hEq.symm)
          exact ⟨x, hx, by rwa [Function.update_of_ne hne], hEq⟩
      simp only [hiff1, hiff2]

theorem bracketVal_all_false (E : CompressedEulerTour T root hT isTop) (j : ℕ) :
    E.bracketVal (fun _ ↦ false) j = 0 := by
  unfold bracketVal
  simp

end CompressedEulerTour

/-! ## Reusable Word-RAM range fill (`fillRangeProg`) -/

/-- Single step of `fillRangeProg`: write `val` to `base + idx` and advance `idx`. -/
@[expose] def fillRangeStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((base, val), idx) => do
    Memory.write (base + idx) val
    pure (idx + 1)

/-- Fill `len` consecutive words starting at `base` with `val`, for `d = ((base, val), len)`. -/
@[expose] def fillRangeProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillRangeStep d.1 d.2 0
  pure ()

theorem fillRangeStep_realizes :
    Realizes .exact fillRangeStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ ↦ 0) := by
  unfold fillRangeStep
  realize
  · exact h.1
  · exact h.2

theorem fillRangeProg_realizes :
    Realizes .exact fillRangeProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ let ((base, _), len) := d; Fits w (base + len)) (fun _ _ ↦ 0) := by
  unfold fillRangeProg
  realize [fillRangeStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ ↦ idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx t ⟨hsum, hfit⟩
  dsimp only [fillRangeStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

theorem preservesAt_fillRangeProg {a : ℕ} {d : (ℕ × ℕ) × ℕ}
    (hout : a < d.1.1 ∨ d.1.1 + d.2 ≤ a) : PreservesAt a (fillRangeProg d) := fun s ↦ by
  rcases d with ⟨⟨base, val⟩, len⟩
  unfold fillRangeProg
  rw [clientState_bind]
  change ((Memory.spec 0).clientState s (iterate fillRangeStep (base, val) len 0)).mem a = s.mem a
  refine (iterate_invariant_of fillRangeStep (base, val)
    (fun rem (idx : ℕ) t ↦ idx + rem = len ∧ t.mem a = s.mem a)
    (fun rem idx t ⟨hsum, hmem⟩ ↦ ?_) ⟨Nat.zero_add _, rfl⟩).2
  unfold fillRangeStep
  simp only [client_simps]
  exact ⟨by omega, (Function.update_of_ne (by dsimp only at hout; omega) _ t.mem).trans hmem⟩

theorem fillRangeProg_mem_eq {base val len : ℕ} (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (fillRangeProg ((base, val), len))
    s'.frontier = s.frontier ∧
    (∀ i < len, s'.mem (base + i) = val) ∧
    (∀ a, a < base ∨ base + len ≤ a → s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of fillRangeStep (base, val)
    (fun rem (idx : ℕ) t ↦ idx + rem = len ∧ t.frontier = s.frontier ∧
      (∀ i < idx, t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + len ≤ a → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfr, hset, hout⟩ ↦ by
      unfold fillRangeStep
      simp only [client_simps]
      rw [clientState_write]
      refine ⟨by omega, hfr, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
      · by_cases heq : i = idx
        · subst heq; simp
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hset i (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a ha)
    (s := s) ⟨Nat.zero_add _, rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ ↦ rfl⟩
  dsimp only [fillRangeProg]
  rw [clientState_bind]
  simpa only [clientState_pure, Nat.add_zero] using ⟨hinv.2.1,
    fun i hi ↦ hinv.2.2.1 i (by omega), hinv.2.2.2⟩

theorem validHistory_fillRangeProg {w F : ℕ} {base val len : ℕ} {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ F ≤ s.frontier) (hend : base + len ≤ F) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRangeProg ((base, val), len))) := by
  unfold fillRangeProg
  refine validHistory_bind_step
    (validHistory_iterate_nat (Inv := fun t ↦ Memory.WellFormed w t ∧ F ≤ t.frontier)
      len 0 (fun idx hidx t ht ↦ ⟨?_, ?_⟩) hs)
    (validHistory_pure _ _ _)
  · unfold fillRangeStep
    exact validHistory_write_bind (by have := ht.2; omega) hval (validHistory_pure _ _ _)
  · unfold fillRangeStep; simp only [client_simps]

theorem memoryCost_fillRangeProg_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (fillRangeProg d) s ≤ d.2 := by
  unfold fillRangeProg
  have hstep : ∀ idx t, memoryCost (fillRangeStep (d.1, idx)) t ≤ 1 := fun idx t ↦ by
    unfold fillRangeStep
    exact le_trans (memoryCost_bind_le (memoryCost_write _ _ t).le fun _ t' ↦
      (memoryCost_pure _ t').le) (by decide)
  exact le_trans (memoryCost_bind_le (memoryCost_iterate_le_of fillRangeStep 1 d.1 hstep d.2 0 s)
    fun _ t ↦ (memoryCost_pure () t).le) (by omega)

end Papers.arxiv_2406_03632

end

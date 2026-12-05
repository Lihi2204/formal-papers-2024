module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.StepOneAutomaton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Step 1: Subset-indexed factors `Q̂_{i,j}` and single-block path bijection

This module formalizes the subset-indexed structured factors and single-block path bijection of
Section 3.1 (`main.tex:613-638, 698-704`) of `arXiv:2411.06569`:

1. Explicit definitions `xiWordOfSubset` (`ξ_I`, `main.tex:633`), `subsetCommMonomial`
   (`c_I(l)`, `main.tex:624, 653-654`), `polySubsetComm` (`Q_{i,j,I}`, `main.tex:624, 631`),
   and `stepOneFactorHat` (`Q̂_{i,j} = ∑_{|I| = s - 1} Q_{i,j,I} · ξ_I`, `main.tex:636`).
2. `isOrderedPowerSum_stepOneFactorHat`: every `Q̂_{i,j}` is an `s`-ordered power-sum polynomial
   over `K[Y ⊔ Z]`.
3. `blockPathOfSubset` and `singleBlock_sum_eq_subset_sum`: exact bijection between
   `(s - 1)`-element subsets `I ⊆ Fin D₁` and valid single-block transition paths of length `D₁`
   in `stepOneAutomaton`.
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Structured factors `Q̂_{i,j}` (`main.tex:624-638`) -/

/-- The `ξ`-monomial `ξ_I` associated to a subset `I ⊆ Fin D₁` of cardinality `s - 1`
(`main.tex:633`). Writing `I = {p₀ < p₁ < ⋯ < p_{s-2}}`, `ξ_I` has exponent `p₀ + 1` on `ξ₀`,
`p_r - p_{r-1}` on `ξ_r` (`1 ≤ r ≤ s - 2`), and `D₁ - 1 - p_{s-2}` on `ξ_{s-1}`. -/
def xiWordOfSubset {s D₁ : ℕ} (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    FreeMonoid (Fin s) :=
  let ord : Fin (s - 1) → Fin D₁ := fun r =>
    (I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
  orderedWord fun r : Fin s =>
    if hr : r.1 < s - 1 then
      if hr0 : r.1 = 0 then
        (ord ⟨0, by omega⟩).1 + 1
      else
        (ord ⟨r.1, hr⟩).1 - (ord ⟨r.1 - 1, by omega⟩).1
    else
      if hpos : 0 < s - 1 then
        D₁ - 1 - (ord ⟨s - 2, by omega⟩).1
      else
        D₁

/-- Explicit ordered-word formula for `xiWordOfSubset`. -/
theorem xiWordOfSubset_eq {s D₁ : ℕ} (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    let ord : Fin (s - 1) → Fin D₁ := fun r =>
      (I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
    xiWordOfSubset I hcard =
      orderedWord fun r : Fin s =>
        if hr : r.1 < s - 1 then
          if hr0 : r.1 = 0 then
            (ord ⟨0, by omega⟩).1 + 1
          else
            (ord ⟨r.1, hr⟩).1 - (ord ⟨r.1 - 1, by omega⟩).1
        else
          if hpos : 0 < s - 1 then
            D₁ - 1 - (ord ⟨s - 2, by omega⟩).1
          else
            D₁ := by
  rw [xiWordOfSubset]

/-- Given a subset `I ⊆ Fin D₁` of size `s - 1` and a word `l` of length `D₁`, the commutative
monomial `c_I(l) ∈ K[Y ⊔ Z]` replaces position `p_r ∈ I` with `y_{r, l[p_r]}` and every position
`t ∉ I` with `z_{l[t]}` (`main.tex:624, 653-654`). -/
noncomputable def subsetCommMonomial (K : Type*) [CommSemiring K] {n s D₁ : ℕ}
    (I : Finset (Fin D₁)) (hcard : #I = s - 1) (l : List (Fin n)) (hlen : l.length = D₁) :
    StepOneCoeff K n s :=
  let ord : Fin (s - 1) → Fin D₁ := fun r =>
    (I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
  (∏ r : Fin (s - 1), MvPolynomial.X (Sum.inr (r, l[(ord r).1]'(by omega)))) *
    ∏ t ∈ Finset.univ with t ∉ I, MvPolynomial.X (Sum.inl (l[t.1]'(by omega)))

/-- Explicit product formula for `subsetCommMonomial`. -/
theorem subsetCommMonomial_eq (K : Type*) [CommSemiring K] {n s D₁ : ℕ}
    (I : Finset (Fin D₁)) (hcard : #I = s - 1) (l : List (Fin n)) (hlen : l.length = D₁) :
    let ord : Fin (s - 1) → Fin D₁ := fun r =>
      (I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
    subsetCommMonomial K I hcard l hlen =
      (∏ r : Fin (s - 1), MvPolynomial.X (Sum.inr (r, l[(ord r).1]'(by omega)))) *
        ∏ t ∈ Finset.univ with t ∉ I, MvPolynomial.X (Sum.inl (l[t.1]'(by omega))) := by
  rw [subsetCommMonomial]

/-- For a homogeneous polynomial `Q ∈ FreeAlgebra K (Fin n)` of degree `D₁` and subset
`I ⊆ Fin D₁` (`#I = s - 1`), `polySubsetComm K Q I hcard` is the commutative polynomial `Q_I`
(`main.tex:624, 631`). -/
noncomputable def polySubsetComm (K : Type*) [CommSemiring K] {n s D₁ : ℕ}
    (Q : FreeAlgebra K (Fin n)) (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    StepOneCoeff K n s :=
  ∑ w ∈ wordSupport Q,
    if hlen : w.toList.length = D₁ then
      MvPolynomial.C (FreeAlgebra.coeff w Q) * subsetCommMonomial K I hcard w.toList hlen
    else 0

/-- Explicit word-support expansion of `polySubsetComm`. -/
theorem polySubsetComm_eq (K : Type*) [CommSemiring K] {n s D₁ : ℕ}
    (Q : FreeAlgebra K (Fin n)) (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    polySubsetComm K Q I hcard =
      ∑ w ∈ wordSupport Q,
        if hlen : w.toList.length = D₁ then
          MvPolynomial.C (FreeAlgebra.coeff w Q) * subsetCommMonomial K I hcard w.toList hlen
        else 0 := by
  rw [polySubsetComm]

/-- The Step-1 structured transform `Q̂ = ∑_{|I| = s - 1} Q_I · ξ_I` of a single factor `Q` of
degree `D₁` (`main.tex:636`). -/
noncomputable def stepOneFactorHat (K : Type*) [CommSemiring K] {n s D₁ : ℕ}
    (Q : FreeAlgebra K (Fin n)) : StepOneAlg K n s :=
  ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
    polySubsetComm K Q I.1 (Finset.mem_powersetCard.mp I.2).2 •
      FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
        (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)

/-- Explicit subset-sum expansion of `stepOneFactorHat`. -/
theorem stepOneFactorHat_eq (K : Type*) [CommSemiring K] {n s D₁ : ℕ}
    (Q : FreeAlgebra K (Fin n)) :
    stepOneFactorHat (s := s) (D₁ := D₁) K Q =
      ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
        polySubsetComm K Q I.1 (Finset.mem_powersetCard.mp I.2).2 •
          FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
            (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2) := by
  rw [stepOneFactorHat]

/-- Every `stepOneFactorHat K Q` is an `s`-ordered power-sum polynomial over `K[Y ⊔ Z]`
(`main.tex:698, 704`). -/
theorem isOrderedPowerSum_stepOneFactorHat {K : Type*} [CommSemiring K] {n s D₁ : ℕ}
    (Q : FreeAlgebra K (Fin n)) :
    IsOrderedPowerSum (stepOneFactorHat (s := s) (D₁ := D₁) K Q) := by
  have hsum : ∀ (t : Finset {I : Finset (Fin D₁) //
      I ∈ (Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)}),
      IsOrderedPowerSum (∑ I ∈ t,
        polySubsetComm K Q I.1 (Finset.mem_powersetCard.mp I.2).2 •
          FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
            (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simpa using isOrderedPowerSum_zero (R := StepOneCoeff K n s) (s := s)
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      refine IsOrderedPowerSum.add ?_ ih
      refine IsOrderedPowerSum.smul _ ?_
      rw [isOrderedPowerSum_iff]
      intro w hw
      rw [FreeAlgebra.coeff_lift_ι, Finsupp.single_apply] at hw
      have hweq : xiWordOfSubset a.1 (Finset.mem_powersetCard.mp a.2).2 = w := by
        by_contra hne; simp [hne] at hw
      subst hweq
      rw [isOrderedWord_iff]
      exact ⟨_, rfl⟩
  exact hsum _

/-! ### Part 2: Single-block subset bijection (`main.tex:627-638`) -/

/-- Bijection from `(s - 1)`-element subsets `I ⊆ Fin D₁` to valid single-block transition paths
of length `D₁` (ending at `q_{s-1}` without resets when `isFinal = true`, or ending with a reset
to `q₀` when `isFinal = false`). -/
def blockPathOfSubset {D₁ : ℕ} (I : Finset (Fin D₁)) (isFinal : Bool) : Fin D₁ → StepOneKind :=
  fun t =>
    if t ∈ I then
      if t.1 + 1 = D₁ ∧ isFinal = false then .resetPenult else .advance
    else
      if t.1 + 1 = D₁ ∧ isFinal = false then .resetLast else .stay

/-- Positions where a path takes a `y`-emitting transition (`advance` or `resetPenult`). -/
private def pathYSet {D₁ : ℕ} (ρ : Fin D₁ → StepOneKind) : Finset (Fin D₁) :=
  Finset.univ.filter fun t => ρ t = .advance ∨ ρ t = .resetPenult

/-- A monotone function `f : Fin D₁ → Fin s` produces `orderedWord` with fiber-cardinality
exponents. -/
private theorem prod_of_monotone_eq_orderedWord {s D₁ : ℕ} (f : Fin D₁ → Fin s)
    (hmono : Monotone f) :
    (List.ofFn fun u : Fin D₁ => FreeMonoid.of (f u)).prod =
      orderedWord fun r : Fin s => #(Finset.univ.filter fun u : Fin D₁ => f u = r) := by
  have htoL : ((List.ofFn fun u : Fin D₁ => FreeMonoid.of (f u)).prod).toList = List.ofFn f := by
    have hgen : ∀ l : List (Fin s), ((l.map FreeMonoid.of).prod).toList = l := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, FreeMonoid.toList_of, iht]; rfl
    have h1 : (List.ofFn fun u : Fin D₁ => FreeMonoid.of (f u)) = (List.ofFn f).map FreeMonoid.of :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [h1, hgen]
  have hpw_lhs : ((List.ofFn fun u : Fin D₁ => FreeMonoid.of (f u)).prod).toList.Pairwise
      (· ≤ ·) := by
    rw [htoL, List.pairwise_iff_getElem]
    intro i j _ _ hlt
    simp only [List.getElem_ofFn]
    exact hmono (Fin.le_def.mpr (le_of_lt hlt))
  have hpw_rhs : (orderedWord fun r : Fin s =>
      #(Finset.univ.filter fun u : Fin D₁ => f u = r)).toList.Pairwise (· ≤ ·) := by
    have hpow_list : ∀ (r : Fin s) (m : ℕ),
        ((FreeMonoid.of r) ^ m).toList = List.replicate m r := by
      intro r m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
    have hgen : ∀ l : List (Fin s), l.Pairwise (· ≤ ·) →
        ((l.map fun r => (FreeMonoid.of r) ^
          #(Finset.univ.filter fun u : Fin D₁ => f u = r)).prod).toList.Pairwise (· ≤ ·) := by
      intro l hp
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.pairwise_cons] at hp
        rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, hpow_list, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), iht hp.2, ?_⟩
        intro x hx y hy
        rcases List.mem_replicate.mp hx with ⟨_, hxa⟩; subst hxa
        have hmem : ∃ b ∈ t, y = b := by
          clear hp iht
          induction t with
          | nil => simp at hy
          | cons c cs ihc =>
            rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, hpow_list,
              List.mem_append, List.mem_replicate] at hy
            rcases hy with ⟨_, hcy⟩ | htail
            · exact ⟨c, by simp, hcy⟩
            · obtain ⟨d, hd, hdy⟩ := ihc htail
              exact ⟨d, List.mem_cons_of_mem c hd, hdy⟩
        obtain ⟨b, hb, hby⟩ := hmem
        exact hby ▸ hp.1 b hb
    rw [orderedWord_eq_prod]
    have hofFn : List.ofFn (fun r : Fin s => (FreeMonoid.of r) ^
        #(Finset.univ.filter fun u : Fin D₁ => f u = r)) =
      (List.finRange s).map (fun r : Fin s => (FreeMonoid.of r) ^
        #(Finset.univ.filter fun u : Fin D₁ => f u = r)) :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hofFn]
    exact hgen (List.finRange s) (by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hlt
      simp only [List.getElem_finRange]; exact Fin.le_def.mpr (le_of_lt hlt))
  have hperm : ((List.ofFn fun u : Fin D₁ => FreeMonoid.of (f u)).prod).toList.Perm
      (orderedWord fun r : Fin s =>
        #(Finset.univ.filter fun u : Fin D₁ => f u = r)).toList := by
    rw [List.perm_iff_count]
    intro r
    have hcnt : ∀ w : FreeMonoid (Fin s), w.toList.count r = wordDegree w r := by
      intro w
      have hgen : ∀ l : List (Fin s), l.count r = wordDegree (FreeMonoid.ofList l) r := by
        intro l
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [FreeMonoid.ofList_cons, wordDegree_mul, wordDegree_of, Finsupp.add_apply,
            Finsupp.single_apply, List.count_cons, ← iht]
          by_cases har : a = r
          · subst har; simp [Nat.add_comm]
          · simp [har]
      rw [← FreeMonoid.ofList_toList w]
      simpa using hgen w.toList
    rw [hcnt, hcnt, wordDegree_orderedWord, ← hcnt, htoL, List.count_eq_length_filter]
    have hofFn_f : List.ofFn f = (List.finRange D₁).map f :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    have h1 : (List.ofFn f).filter (· == r) =
        ((List.finRange D₁).filter (fun u => f u == r)).map f := by
      rw [hofFn_f, List.filter_map]; rfl
    rw [h1, List.length_map]
    have h2 : ∀ l : List (Fin D₁), l.Nodup →
        (l.filter fun u => f u == r).length = #(l.toFinset.filter fun u => f u = r) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.nodup_cons] at hnd
        rw [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
        by_cases har : f a = r
        · simp only [har, beq_self_eq_true, ↓reduceIte, List.length_cons]
          rw [Finset.card_insert_of_notMem (by simp [hnd.1]), iht hnd.2]
        · simp only [har, beq_eq_false_iff_ne.mpr har, ↓reduceIte]
          exact iht hnd.2
    rw [h2 _ (List.nodup_finRange D₁)]
    congr 1; ext u; simp
  have hlist_eq := List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    hpw_lhs hpw_rhs hperm
  exact (FreeMonoid.ofList_toList _).symm.trans
    ((congrArg FreeMonoid.ofList hlist_eq).trans (FreeMonoid.ofList_toList _))

/-- Prefix state invariant along a no-reset prefix of `ρ`: state after `m` steps equals the
number of `y`-transitions before `m`. -/
private theorem prefix_state_eq_yCount {s D₁ : ℕ} (hs : 2 ≤ s) (ρ : Fin D₁ → StepOneKind)
    (m : ℕ) (hm : m ≤ D₁)
    (hnr : ∀ t : Fin D₁, t.1 < m → (ρ t).isReset = false)
    (hadv : ∀ t : Fin D₁, t.1 < m → ρ t = .advance →
      (#(Finset.univ.filter fun u : Fin D₁ => u.1 < t.1 ∧ u ∈ pathYSet ρ)) + 1 < s) :
    ∃ hlt : (#(Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ)) < s,
      stepOneRunState hs ⟨0, by omega⟩ (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) =
        some ⟨#(Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ), hlt⟩ := by
  induction m with
  | zero =>
    refine ⟨by simp; omega, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨hlt_m, hrun_m⟩ := ih (by omega)
      (fun t ht => hnr t (by omega))
      (fun t ht => hadv t (by omega))
    have hlist_split : (List.ofFn fun u : Fin (m + 1) => ρ ⟨u.1, by omega⟩) =
        (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) ++ [ρ ⟨m, hm⟩] := by
      refine List.ext_getElem (by simp) fun i h1 _ => ?_
      simp only [List.length_ofFn] at h1
      rw [List.getElem_ofFn]
      by_cases hi : i < m
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      · have him : i = m := by omega
        subst him
        rw [List.getElem_append_right (by simp)]
        simp
    have hnr_m : (ρ ⟨m, hm⟩).isReset = false := hnr ⟨m, hm⟩ (by dsimp; omega)
    have hcard_step :
        #(Finset.univ.filter fun u : Fin D₁ => u.1 < m + 1 ∧ u ∈ pathYSet ρ) =
        #(Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ) +
          if ρ ⟨m, hm⟩ = .advance then 1 else 0 := by
      have hunion : (Finset.univ.filter fun u : Fin D₁ => u.1 < m + 1 ∧ u ∈ pathYSet ρ) =
          if ρ ⟨m, hm⟩ = .advance then
            insert ⟨m, hm⟩ (Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ)
          else
            Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ := by
        ext u
        by_cases hadv_m : ρ ⟨m, hm⟩ = .advance
        · simp only [hadv_m, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hlt, hy⟩
            by_cases hum : u.1 = m
            · exact Or.inl (Fin.ext hum)
            · exact Or.inr ⟨by omega, hy⟩
          · rintro (rfl | ⟨hlt, hy⟩)
            · exact ⟨Nat.lt_succ_self m, by simp [pathYSet, hadv_m]⟩
            · exact ⟨by omega, hy⟩
        · simp only [hadv_m, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hy⟩
            refine ⟨?_, hy⟩
            by_contra hge
            have hum : u = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            subst hum
            simp only [pathYSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            rcases hy with ha | hrp
            · exact hadv_m ha
            · simp [hrp] at hnr_m
          · rintro ⟨hlt, hy⟩
            exact ⟨by omega, hy⟩
      rw [hunion]
      split_ifs with hadv_m
      · rw [Finset.card_insert_of_notMem]; simp
      · simp
    have hlt_succ : #(Finset.univ.filter fun u : Fin D₁ => u.1 < m + 1 ∧ u ∈ pathYSet ρ) < s := by
      rw [hcard_step]
      split_ifs with hadv_m
      · exact hadv ⟨m, hm⟩ (by dsimp; omega) hadv_m
      · omega
    refine ⟨hlt_succ, ?_⟩
    rw [hlist_split, stepOneRunState_append, hrun_m]
    simp only [stepOneRunState_cons, stepOneRunState_nil]
    cases hkm : ρ ⟨m, hm⟩ with
    | stay =>
      simp only [stepOneNext_stay, Option.some.injEq]
      ext; dsimp; rw [hcard_step]; simp [hkm]
    | advance =>
      have hlt_a : (#(Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ)) + 1 < s :=
        hadv ⟨m, hm⟩ (by dsimp; omega) hkm
      simp only [stepOneNext_advance, hlt_a, ↓reduceDIte, Option.some.injEq]
      ext; dsimp; rw [hcard_step]; simp [hkm]
    | resetPenult => simp [hkm] at hnr_m
    | resetLast => simp [hkm] at hnr_m

/-- Forward direction of the single-block bijection: `blockPathOfSubset I isFinal` is valid and
emits `subsetCommMonomial K I · xiWordOfSubset I`. -/
private theorem blockPath_valid_and_monomial {K : Type*} [CommSemiring K] {n s D₁ : ℕ}
    (hs : 2 ≤ s) (l : List (Fin n)) (hlen : l.length = D₁) (isFinal : Bool)
    (I : Finset (Fin D₁)) (hcard : #I = s - 1) :
    let ρ := blockPathOfSubset I isFinal
    ((∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ t).isReset = false) ∧
     (if isFinal then
        (∀ t : Fin D₁, (ρ t).isReset = false) ∧
        stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩
      else
        (∃ _ : 0 < D₁, (ρ ⟨D₁ - 1, by omega⟩).isReset = true) ∧
        stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨0, by omega⟩)) ∧
    stepOnePathMonomial K hs ⟨0, by omega⟩ l (List.ofFn ρ) =
      subsetCommMonomial K I hcard l hlen •
        FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s)) (xiWordOfSubset I hcard) := by
  classical
  dsimp only
  set ρ := blockPathOfSubset I isFinal
  have hySet_eq : pathYSet ρ = I := by
    ext t
    simp only [pathYSet, ρ, blockPathOfSubset, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : t ∈ I <;> by_cases hlast : t.1 + 1 = D₁ ∧ isFinal = false <;> simp [ht, hlast]
  have hD1_pos : 0 < D₁ := by
    have : s - 1 ≤ D₁ := by
      calc s - 1 = #I := hcard.symm
        _ ≤ #(Finset.univ : Finset (Fin D₁)) := Finset.card_le_univ I
        _ = D₁ := Fintype.card_fin D₁
    omega
  have hnr_init : ∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ t).isReset = false := by
    intro t ht
    have hne : ¬ (t.1 + 1 = D₁ ∧ isFinal = false) := fun h => by omega
    simp only [ρ, blockPathOfSubset, hne, ↓reduceIte]
    split_ifs <;> simp
  let c (m : ℕ) : ℕ := #(Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ I)
  have hc_le : ∀ m, c m ≤ s - 1 := fun m =>
    (Finset.card_le_card fun u hu => (Finset.mem_filter.mp hu).2.2).trans (le_of_eq hcard)
  have hc_lt_of_mem : ∀ t : Fin D₁, t ∈ I → c t.1 < s - 1 := by
    intro t ht
    have hssub : (Finset.univ.filter fun u : Fin D₁ => u.1 < t.1 ∧ u ∈ I) ⊂ I := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun u hu => (Finset.mem_filter.mp hu).2.2, fun heq => ?_⟩
      have hmem : t ∈ Finset.univ.filter fun u : Fin D₁ => u.1 < t.1 ∧ u ∈ I := by
        rw [heq]; exact ht
      simp at hmem
    have := Finset.card_lt_card hssub
    dsimp [c]; omega
  have hrun_prefix : ∀ (m : ℕ) (hm : m < D₁),
      stepOneRunState hs ⟨0, by omega⟩ (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) =
        some ⟨c m, by have := hc_le m; omega⟩ := by
    intro m hm
    obtain ⟨hlt, hrun⟩ := prefix_state_eq_yCount hs ρ m (by omega)
      (fun t ht => hnr_init t (by omega))
      (fun t _ hadv => by
        have htI : t ∈ I := by rw [← hySet_eq]; simp [pathYSet, hadv]
        have hlt_t := hc_lt_of_mem t htI
        dsimp [c] at hlt_t
        rw [hySet_eq]
        omega)
    convert hrun using 2
    ext; dsimp [c]; rw [hySet_eq]
  have hsplit_all : List.ofFn ρ =
      (List.ofFn fun u : Fin (D₁ - 1) => ρ ⟨u.1, by omega⟩) ++ [ρ ⟨D₁ - 1, by omega⟩] := by
    refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    by_cases hi : i < D₁ - 1
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
    · have hie : i = D₁ - 1 := by omega
      subst hie
      rw [List.getElem_append_right (by simp)]; simp
  have hrun_last_pre := hrun_prefix (D₁ - 1) (by omega)
  have hc_last : c (D₁ - 1) = if (⟨D₁ - 1, by omega⟩ : Fin D₁) ∈ I then s - 2 else s - 1 := by
    have heq : (Finset.univ.filter fun u : Fin D₁ => u.1 < D₁ - 1 ∧ u ∈ I) =
        I.erase ⟨D₁ - 1, by omega⟩ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hlt, hu⟩
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hu⟩
      · rintro ⟨hne, hu⟩
        exact ⟨by have : u.1 ≠ D₁ - 1 := fun h => hne (Fin.ext h); omega, hu⟩
    dsimp only [c]; rw [heq]
    by_cases hmem : (⟨D₁ - 1, by omega⟩ : Fin D₁) ∈ I
    · rw [Finset.card_erase_of_mem hmem, hcard]; simp only [hmem, ↓reduceIte]; omega
    · rw [Finset.erase_eq_of_notMem hmem, hcard]; simp [hmem]
  have hcond_valid :
      (∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ t).isReset = false) ∧
      (if isFinal then
        (∀ t : Fin D₁, (ρ t).isReset = false) ∧
        stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩
      else
        (∃ _ : 0 < D₁, (ρ ⟨D₁ - 1, by omega⟩).isReset = true) ∧
        stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨0, by omega⟩) := by
    refine ⟨hnr_init, ?_⟩
    cases isFinal with
    | true =>
      simp only [↓reduceIte]
      refine ⟨fun t => by
        simp only [ρ, blockPathOfSubset, Bool.true_eq_false, and_false, ↓reduceIte]
        split_ifs <;> simp, ?_⟩
      rw [hsplit_all, stepOneRunState_append, hrun_last_pre]
      simp only [stepOneRunState_cons, stepOneRunState_nil, ρ, blockPathOfSubset,
        Bool.true_eq_false, and_false, ↓reduceIte]
      by_cases hmem : (⟨D₁ - 1, by omega⟩ : Fin D₁) ∈ I
      · simp only [hmem, ↓reduceIte, stepOneNext_advance]
        have hlt : c (D₁ - 1) + 1 < s := by rw [hc_last]; simp only [hmem, ↓reduceIte]; omega
        simp only [hlt, ↓reduceDIte, Option.some.injEq]
        ext; dsimp; rw [hc_last]; simp only [hmem, ↓reduceIte]; omega
      · simp only [hmem, ↓reduceIte, stepOneNext_stay, Option.some.injEq]
        ext; dsimp; rw [hc_last]; simp [hmem]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlast_eq : (D₁ - 1) + 1 = D₁ ∧ false = false := ⟨by omega, rfl⟩
      refine ⟨⟨hD1_pos, ?_⟩, ?_⟩
      · simp only [ρ, blockPathOfSubset]
        have h1 : (⟨D₁ - 1, by omega⟩ : Fin D₁).1 + 1 = D₁ ∧ false = false := hlast_eq
        by_cases hmem : (⟨D₁ - 1, by omega⟩ : Fin D₁) ∈ I
        · simp [hmem, h1]
        · simp [hmem, h1]
      · rw [hsplit_all, stepOneRunState_append, hrun_last_pre]
        simp only [stepOneRunState_cons, stepOneRunState_nil, ρ, blockPathOfSubset]
        by_cases hmem : (⟨D₁ - 1, by omega⟩ : Fin D₁) ∈ I
        · have hcond : (⟨D₁ - 1, by omega⟩ : Fin D₁).1 + 1 = D₁ ∧ false = false := hlast_eq
          have hc2 : c (D₁ - 1) = s - 2 := by rw [hc_last]; simp [hmem]
          simp [hmem, hcond, hc2]
        · have hcond : (⟨D₁ - 1, by omega⟩ : Fin D₁).1 + 1 = D₁ ∧ false = false := hlast_eq
          have hc1 : c (D₁ - 1) = s - 1 := by rw [hc_last]; simp [hmem]
          simp [hmem, hcond, hc1]
  have hcomm_prefix : ∀ (m : ℕ) (hm : m ≤ D₁),
      stepOnePathComm K hs ⟨0, by omega⟩ (l.take m)
        (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) =
      ∏ u ∈ (Finset.univ.filter fun u : Fin D₁ => u.1 < m),
        if hmem : u ∈ I then
          MvPolynomial.X (Sum.inr (⟨c u.1, hc_lt_of_mem u hmem⟩, l[u.1]'(by omega)))
        else
          MvPolynomial.X (Sum.inl (l[u.1]'(by omega))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt_m : m < D₁ := by omega
      have htake : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] :=
        List.take_add_one.trans (by rw [List.getElem?_eq_getElem (by omega)]; rfl)
      have hofFn_split : (List.ofFn fun u : Fin (m + 1) => ρ ⟨u.1, by omega⟩) =
          (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) ++ [ρ ⟨m, hlt_m⟩] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]; simp
      rw [htake, hofFn_split, stepOnePathComm_append hs ⟨0, by omega⟩
        ⟨c m, by have := hc_le m; omega⟩ _ _ _ _ (by simp; omega) (hrun_prefix m hlt_m),
        ih (by omega)]
      have hfilt_split : (Finset.univ.filter fun u : Fin D₁ => u.1 < m + 1) =
          insert ⟨m, hlt_m⟩ (Finset.univ.filter fun u : Fin D₁ => u.1 < m) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hum : u.1 = m
          · exact Or.inl (Fin.ext hum)
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · dsimp; omega
          · omega
      rw [hfilt_split, Finset.prod_insert (by simp), mul_comm]
      congr 1
      simp only [stepOnePathComm_cons_cons, stepOnePathComm_nil_left, ρ, blockPathOfSubset]
      by_cases hmem : (⟨m, hlt_m⟩ : Fin D₁) ∈ I
      · have hcm_lt : c m < s - 1 := hc_lt_of_mem ⟨m, hlt_m⟩ hmem
        simp only [hmem, ↓reduceIte, ↓reduceDIte]
        by_cases hlast : m + 1 = D₁ ∧ isFinal = false
        · simp only [hlast, and_self, ↓reduceIte, stepOneNext_resetPenult]
          have hcm2 : c m = s - 2 := by
            have hm1 : m = D₁ - 1 := by omega
            subst hm1
            rw [hc_last]; simp [hmem]
          simp only [hcm2, ↓reduceIte, stepOneCommWeight_resetPenult, mul_one]
        · simp only [hlast, ↓reduceIte, stepOneNext_advance]
          have hlt_s : c m + 1 < s := by omega
          simp only [hlt_s, ↓reduceDIte, stepOneCommWeight_advance, hcm_lt, mul_one]
      · simp only [hmem, ↓reduceIte, ↓reduceDIte]
        by_cases hlast : m + 1 = D₁ ∧ isFinal = false
        · simp only [hlast, and_self, ↓reduceIte, stepOneNext_resetLast]
          have hcm1 : c m = s - 1 := by
            have hm1 : m = D₁ - 1 := by omega
            subst hm1
            rw [hc_last]; simp [hmem]
          simp only [hcm1, ↓reduceIte, stepOneCommWeight_resetLast, mul_one]
        · simp [hlast]
  have hxi_prefix : ∀ (m : ℕ) (hm : m ≤ D₁),
      stepOnePathXi hs ⟨0, by omega⟩ (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) =
      (List.ofFn fun u : Fin m =>
        FreeMonoid.of (⟨c u.1, by have := hc_le u.1; omega⟩ : Fin s)).prod := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt_m : m < D₁ := by omega
      have hofFn_split : (List.ofFn fun u : Fin (m + 1) => ρ ⟨u.1, by omega⟩) =
          (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) ++ [ρ ⟨m, hlt_m⟩] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]; simp
      have hprod_split :
          (List.ofFn fun u : Fin (m + 1) =>
            FreeMonoid.of (⟨c u.1, by have := hc_le u.1; omega⟩ : Fin s)) =
          (List.ofFn fun u : Fin m =>
            FreeMonoid.of (⟨c u.1, by have := hc_le u.1; omega⟩ : Fin s)) ++
            [FreeMonoid.of (⟨c m, by have := hc_le m; omega⟩ : Fin s)] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]; simp
      rw [hofFn_split, hprod_split, List.prod_append, List.prod_singleton,
        stepOnePathXi_append hs ⟨0, by omega⟩ ⟨c m, by have := hc_le m; omega⟩ _ _
          (hrun_prefix m hlt_m), ih (by omega)]
      congr 1
      simp only [stepOnePathXi_cons, stepOnePathXi_nil, ρ, blockPathOfSubset]
      by_cases hmem : (⟨m, hlt_m⟩ : Fin D₁) ∈ I
      · have hcm_lt : c m < s - 1 := hc_lt_of_mem ⟨m, hlt_m⟩ hmem
        simp only [hmem, ↓reduceIte]
        by_cases hlast : m + 1 = D₁ ∧ isFinal = false
        · have hcm2 : c m = s - 2 := by
            have hm1 : m = D₁ - 1 := by omega
            subst hm1
            rw [hc_last]; simp [hmem]
          simp [hlast, hcm2]
        · have hlt_s : c m + 1 < s := by omega
          simp [hlast, hlt_s]
      · simp only [hmem, ↓reduceIte]
        by_cases hlast : m + 1 = D₁ ∧ isFinal = false
        · have hcm1 : c m = s - 1 := by
            have hm1 : m = D₁ - 1 := by omega
            subst hm1
            rw [hc_last]; simp [hmem]
          simp [hlast, hcm1]
        · simp [hlast]
  let ord : Fin (s - 1) → Fin D₁ := fun r =>
    (I.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
  have hord_strict : StrictMono ord := by
    intro r₁ r₂ hlt
    have hpw := I.pairwise_sort (· ≤ ·)
    have hle : ord r₁ ≤ ord r₂ :=
      List.pairwise_iff_getElem.mp hpw r₁.1 r₂.1
        (by rw [Finset.length_sort, hcard]; exact r₁.2)
        (by rw [Finset.length_sort, hcard]; exact r₂.2) hlt
    have hne : ord r₁ ≠ ord r₂ := fun heq =>
      Nat.ne_of_lt hlt ((List.Nodup.getElem_inj_iff (I.sort_nodup (· ≤ ·))).mp heq)
    exact lt_of_le_of_ne hle hne
  have hord_mem : ∀ r : Fin (s - 1), ord r ∈ I := fun r =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hc_ord : ∀ r : Fin (s - 1), c (ord r).1 = r.1 := by
    intro r
    have hbij : (Finset.univ.filter fun u : Fin D₁ => u.1 < (ord r).1 ∧ u ∈ I) =
        Finset.image ord (Finset.univ.filter fun j : Fin (s - 1) => j.1 < r.1) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt, huI⟩
        have hu_sort : u ∈ I.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr huI
        rw [List.mem_iff_getElem] at hu_sort
        obtain ⟨j, hj, rfl⟩ := hu_sort
        have hj' : j < s - 1 := by rw [Finset.length_sort, hcard] at hj; exact hj
        refine ⟨⟨j, hj'⟩, ?_, rfl⟩
        by_contra hge
        have hle : ord r ≤ ord ⟨j, hj'⟩ :=
          hord_strict.monotone (Fin.le_def.mpr (by dsimp at hge ⊢; omega))
        exact Nat.not_lt.mpr hle hlt
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hord_strict hj, hord_mem j⟩
    dsimp only [c]
    rw [hbij, Finset.card_image_of_injective _ hord_strict.injective]
    have hbi : (Finset.univ.filter fun j : Fin (s - 1) => j.1 < r.1) =
        Finset.image (fun t : Fin r.1 => (⟨t.1, Nat.lt_trans t.2 r.2⟩ : Fin (s - 1)))
          Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hlt => ⟨⟨j.1, hlt⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩
    have hinj_r : Function.Injective
        (fun t : Fin r.1 => (⟨t.1, Nat.lt_trans t.2 r.2⟩ : Fin (s - 1))) :=
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (s - 1) → ℕ) h)
    rw [hbi, Finset.card_image_of_injective _ hinj_r, Finset.card_univ, Fintype.card_fin]
  have hcomm_eq : stepOnePathComm K hs ⟨0, by omega⟩ l (List.ofFn ρ) =
      subsetCommMonomial K I hcard l hlen := by
    have hcommD := hcomm_prefix D₁ le_rfl
    rw [List.take_of_length_le (le_of_eq hlen)] at hcommD
    have hfilt_all : (Finset.univ.filter fun u : Fin D₁ => u.1 < D₁) = Finset.univ := by
      ext u; simp
    rw [hfilt_all] at hcommD
    have heq_ofFn : (List.ofFn fun u : Fin D₁ => ρ ⟨u.1, by omega⟩) = List.ofFn ρ := rfl
    rw [heq_ofFn] at hcommD
    rw [hcommD, subsetCommMonomial,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : Fin D₁ => u ∈ I)]
    congr 1
    · have hfiltI : (Finset.univ.filter fun u : Fin D₁ => u ∈ I) = I := by ext u; simp
      rw [hfiltI]
      symm
      refine Finset.prod_bij (fun r _ => ord r) (fun r _ => hord_mem r)
        (fun _ _ _ _ h => hord_strict.injective h)
        (fun u hu => by
          have hu_s : u ∈ I.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hu
          rw [List.mem_iff_getElem] at hu_s
          obtain ⟨j, hj, rfl⟩ := hu_s
          exact ⟨⟨j, by rw [Finset.length_sort, hcard] at hj; exact hj⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ => by
          simp only [hord_mem r, ↓reduceDIte]
          congr 2; exact Prod.ext (Fin.ext (hc_ord r).symm) rfl)
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
  have hxi_eq : stepOnePathXi hs ⟨0, by omega⟩ (List.ofFn ρ) = xiWordOfSubset I hcard := by
    have hxiD := hxi_prefix D₁ le_rfl
    have heq_ofFn : (List.ofFn fun u : Fin D₁ => ρ ⟨u.1, by omega⟩) = List.ofFn ρ := rfl
    rw [heq_ofFn] at hxiD
    rw [hxiD]
    have hc_mono : ∀ u₁ u₂ : Fin D₁, u₁ ≤ u₂ → c u₁.1 ≤ c u₂.1 := fun _ _ hle =>
      Finset.card_le_card fun _ hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨Nat.lt_of_lt_of_le hx.1 hle, hx.2⟩
    rw [prod_of_monotone_eq_orderedWord (fun u : Fin D₁ => ⟨c u.1, by have := hc_le u.1; omega⟩)
      (fun u₁ u₂ h => hc_mono u₁ u₂ h), xiWordOfSubset]
    congr 1; funext r
    have hinterval : ∀ (a b : ℕ), a ≤ b → b ≤ D₁ →
        #(Finset.univ.filter fun u : Fin D₁ => a ≤ u.1 ∧ u.1 < b) = b - a := by
      intro a b hab hb
      have hbi : (Finset.univ.filter fun u : Fin D₁ => a ≤ u.1 ∧ u.1 < b) =
          Finset.image (fun t : Fin (b - a) => (⟨a + t.1, by omega⟩ : Fin D₁)) Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u.1 - a, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨t, ht⟩ => by subst ht; dsimp; omega⟩
      have hinj_ab : Function.Injective
          (fun t : Fin (b - a) => (⟨a + t.1, by omega⟩ : Fin D₁)) := fun _ _ h => by
        ext; have := congrArg Fin.val h; dsimp at this; omega
      rw [hbi, Finset.card_image_of_injective _ hinj_ab, Finset.card_univ, Fintype.card_fin]
    have hpos_s1 : 0 < s - 1 := by omega
    have hfilt_eq :
        (Finset.univ.filter fun u : Fin D₁ =>
          (⟨c u.1, by have := hc_le u.1; omega⟩ : Fin s) = r) =
        Finset.univ.filter fun u : Fin D₁ => c u.1 = r.1 := by
      ext u; simp [Fin.ext_iff]
    rw [hfilt_eq]
    by_cases hr : r.1 < s - 1
    · simp only [hr, ↓reduceDIte]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceDIte]
        have hset : (Finset.univ.filter fun u : Fin D₁ => c u.1 = 0) =
            Finset.univ.filter fun u : Fin D₁ => 0 ≤ u.1 ∧ u.1 < (ord ⟨0, by omega⟩).1 + 1 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
          constructor
          · intro hc0
            by_contra hge
            have hmem : ord ⟨0, by omega⟩ ∈
                Finset.univ.filter fun x : Fin D₁ => x.1 < u.1 ∧ x ∈ I :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hord_mem _⟩
            have := Finset.card_pos.mpr ⟨_, hmem⟩
            dsimp [c] at hc0; omega
          · intro hle
            dsimp [c]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨hxlt, hxI⟩
            have hx_s : x ∈ I.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxI
            rw [List.mem_iff_getElem] at hx_s
            obtain ⟨j, hj, rfl⟩ := hx_s
            have hj' : j < s - 1 := by rw [Finset.length_sort, hcard] at hj; exact hj
            have h0le : (ord ⟨0, by omega⟩).1 ≤ (ord ⟨j, hj'⟩).1 :=
              hord_strict.monotone (Fin.le_def.mpr (Nat.zero_le j))
            dsimp [ord] at h0le hle hxlt; omega
        rw [hset, hinterval 0 ((ord ⟨0, by omega⟩).1 + 1) (Nat.zero_le _) (by omega), Nat.sub_zero]
      · simp only [hr0, ↓reduceDIte]
        have hset : (Finset.univ.filter fun u : Fin D₁ => c u.1 = r.1) =
            Finset.univ.filter fun u : Fin D₁ =>
              (ord ⟨r.1 - 1, by omega⟩).1 + 1 ≤ u.1 ∧ u.1 < (ord ⟨r.1, hr⟩).1 + 1 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hcu
            constructor
            · by_contra hlt
              have hcle := hc_mono u (ord ⟨r.1 - 1, by omega⟩) (Fin.le_def.mpr (by omega))
              rw [hcu, hc_ord ⟨r.1 - 1, by omega⟩] at hcle; dsimp at hcle; omega
            · by_contra hge
              have hlt : (ord ⟨r.1, hr⟩).1 < u.1 := by omega
              have hsub : insert (ord ⟨r.1, hr⟩)
                  (Finset.univ.filter fun x : Fin D₁ => x.1 < (ord ⟨r.1, hr⟩).1 ∧ x ∈ I) ⊆
                  (Finset.univ.filter fun x : Fin D₁ => x.1 < u.1 ∧ x ∈ I) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                rcases hx with rfl | ⟨h1, h2⟩
                · exact ⟨hlt, hord_mem _⟩
                · exact ⟨Nat.lt_trans h1 hlt, h2⟩
              have hcard_le := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp)] at hcard_le
              have hord_c := hc_ord ⟨r.1, hr⟩
              dsimp [c] at hord_c hcu; omega
          · rintro ⟨hlo, hhi⟩
            have hge_c : r.1 ≤ c u.1 := by
              have hsub : insert (ord ⟨r.1 - 1, by omega⟩)
                  (Finset.univ.filter fun x : Fin D₁ =>
                    x.1 < (ord ⟨r.1 - 1, by omega⟩).1 ∧ x ∈ I) ⊆
                  (Finset.univ.filter fun x : Fin D₁ => x.1 < u.1 ∧ x ∈ I) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                rcases hx with rfl | ⟨h1, h2⟩
                · exact ⟨by omega, hord_mem _⟩
                · exact ⟨by omega, h2⟩
              have hcard_le := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp)] at hcard_le
              have hord_c := hc_ord ⟨r.1 - 1, by omega⟩
              dsimp [c] at hord_c ⊢; omega
            have hle_c : c u.1 ≤ r.1 := by
              have h := hc_mono u (ord ⟨r.1, hr⟩) (Fin.le_def.mpr (by omega))
              rw [hc_ord ⟨r.1, hr⟩] at h; exact h
            omega
        rw [hset, hinterval ((ord ⟨r.1 - 1, by omega⟩).1 + 1) ((ord ⟨r.1, hr⟩).1 + 1)
          (by have := hord_strict (show (⟨r.1 - 1, by omega⟩ : Fin (s - 1)) < ⟨r.1, hr⟩ by
            exact Fin.lt_def.mpr (by dsimp; omega)); exact Nat.succ_le_succ (le_of_lt this))
          (by omega)]
        dsimp only [ord]; omega
    · simp only [hr, hpos_s1, ↓reduceDIte]
      have hr_eq : r.1 = s - 1 := by omega
      rw [hr_eq]
      have hset : (Finset.univ.filter fun u : Fin D₁ => c u.1 = s - 1) =
          Finset.univ.filter fun u : Fin D₁ =>
            (ord ⟨s - 2, by omega⟩).1 + 1 ≤ u.1 ∧ u.1 < D₁ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u.2, and_true]
        constructor
        · intro hcu
          by_contra hlt
          have hcle := hc_mono u (ord ⟨s - 2, by omega⟩) (Fin.le_def.mpr (by omega))
          rw [hcu, hc_ord ⟨s - 2, by omega⟩] at hcle; dsimp at hcle; omega
        · intro hlo
          have hge_c : s - 1 ≤ c u.1 := by
            have hsub : insert (ord ⟨s - 2, by omega⟩)
                (Finset.univ.filter fun x : Fin D₁ =>
                  x.1 < (ord ⟨s - 2, by omega⟩).1 ∧ x ∈ I) ⊆
                (Finset.univ.filter fun x : Fin D₁ => x.1 < u.1 ∧ x ∈ I) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with rfl | ⟨h1, h2⟩
              · exact ⟨by omega, hord_mem _⟩
              · exact ⟨by omega, h2⟩
            have hcard_le := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp)] at hcard_le
            have hord_c := hc_ord ⟨s - 2, by omega⟩
            dsimp [c] at hord_c ⊢; omega
          have hle_c := hc_le u.1
          omega
      rw [hset, hinterval ((ord ⟨s - 2, by omega⟩).1 + 1) D₁ (by omega) le_rfl]
      dsimp only [ord]; omega
  exact ⟨hcond_valid, by rw [stepOnePathMonomial_eq, hcomm_eq, hxi_eq]⟩

/-- Reverse direction of the single-block bijection: any valid single-block path `ρ` satisfies
`#(pathYSet ρ) = s - 1` and `ρ = blockPathOfSubset (pathYSet ρ) isFinal`. -/
private theorem valid_blockPath_eq_of_subset {s D₁ : ℕ} (hs : 2 ≤ s) (isFinal : Bool)
    (ρ : Fin D₁ → StepOneKind)
    (hnr : ∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ t).isReset = false)
    (hcond : if isFinal then
        (∀ t : Fin D₁, (ρ t).isReset = false) ∧
        stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩
      else
        (∃ _ : 0 < D₁, (ρ ⟨D₁ - 1, by omega⟩).isReset = true) ∧
        stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨0, by omega⟩) :
    #(pathYSet ρ) = s - 1 ∧ ρ = blockPathOfSubset (pathYSet ρ) isFinal := by
  have hcount_noReset : ∀ (p q : Fin s) (ks : List StepOneKind),
      (∀ k ∈ ks, k.isReset = false) →
      stepOneRunState hs p ks = some q →
      (ks.count .advance) + p.1 = q.1 := by
    intro p q ks
    induction ks generalizing p with
    | nil =>
      intro _ hrun; simp only [stepOneRunState_nil, Option.some.injEq] at hrun; subst hrun; simp
    | cons k ks' ih =>
      intro hno hrun
      have hk := hno k (by simp)
      simp only [stepOneRunState_cons] at hrun
      cases hst : stepOneNext hs p k with
      | none => simp [hst] at hrun
      | some p' =>
        rw [hst] at hrun
        have hih := ih p' (fun x hx => hno x (List.mem_cons_of_mem k hx)) hrun
        cases k with
        | stay =>
          simp only [stepOneNext_stay, Option.some.injEq] at hst; subst hst
          simp [hih]
        | advance =>
          simp only [stepOneNext_advance] at hst; split_ifs at hst with hlt
          injection hst with hp'; subst hp'
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
          dsimp at hih; omega
        | resetPenult => simp at hk
        | resetLast => simp at hk
  have hcount_eq_card : ∀ (m : ℕ) (hm : m ≤ D₁),
      (∀ t : Fin D₁, t.1 < m → (ρ t).isReset = false) →
      ((List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩).count .advance) =
        #(Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ) := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro hm hnr_m
      have hsp : (List.ofFn fun u : Fin (m + 1) => ρ ⟨u.1, by omega⟩) =
          (List.ofFn fun u : Fin m => ρ ⟨u.1, by omega⟩) ++ [ρ ⟨m, hm⟩] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_ofFn] at h1
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]; simp
      rw [hsp, List.count_append, ih (by omega) (fun t ht => hnr_m t (by omega))]
      have hnr_last : (ρ ⟨m, hm⟩).isReset = false := hnr_m ⟨m, hm⟩ (by dsimp; omega)
      have hfilt : (Finset.univ.filter fun u : Fin D₁ => u.1 < m + 1 ∧ u ∈ pathYSet ρ) =
          if ρ ⟨m, hm⟩ = .advance then
            insert ⟨m, hm⟩ (Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ)
          else
            Finset.univ.filter fun u : Fin D₁ => u.1 < m ∧ u ∈ pathYSet ρ := by
        ext u
        by_cases hadv : ρ ⟨m, hm⟩ = .advance
        · simp only [hadv, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hlt, hy⟩; by_cases hum : u.1 = m
            · exact Or.inl (Fin.ext hum)
            · exact Or.inr ⟨by omega, hy⟩
          · rintro (rfl | ⟨hlt, hy⟩)
            · exact ⟨by dsimp; omega, by simp [pathYSet, hadv]⟩
            · exact ⟨by omega, hy⟩
        · simp only [hadv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hy⟩; refine ⟨?_, hy⟩
            by_contra hge
            have hum : u = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            subst hum
            simp only [pathYSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            rcases hy with ha | hrp
            · exact hadv ha
            · simp [hrp] at hnr_last
          · rintro ⟨hlt, hy⟩; exact ⟨by omega, hy⟩
      rw [hfilt]
      by_cases hadv : ρ ⟨m, hm⟩ = .advance
      · simp only [hadv, ↓reduceIte, List.count_singleton, beq_self_eq_true]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp only [hadv, ↓reduceIte, List.count_singleton,
          beq_eq_false_iff_ne.mpr hadv, Bool.false_eq_true, add_zero]
  cases isFinal with
  | true =>
    simp only [↓reduceIte] at hcond
    obtain ⟨hno, hrun⟩ := hcond
    have hcnt := hcount_noReset ⟨0, by omega⟩ ⟨s - 1, by omega⟩ (List.ofFn ρ)
      (fun k hk => by rw [List.mem_ofFn] at hk; obtain ⟨t, rfl⟩ := hk; exact hno t) hrun
    have hcD := hcount_eq_card D₁ le_rfl (fun t _ => hno t)
    have hfiltD : (Finset.univ.filter fun u : Fin D₁ => u.1 < D₁ ∧ u ∈ pathYSet ρ) =
        pathYSet ρ := by ext u; simp
    rw [hfiltD] at hcD
    have hcard : #(pathYSet ρ) = s - 1 := by
      have heq_ofFn : (List.ofFn fun u : Fin D₁ => ρ ⟨u.1, by omega⟩) = List.ofFn ρ := rfl
      rw [heq_ofFn] at hcD; dsimp at hcnt; omega
    refine ⟨hcard, ?_⟩
    funext t
    simp only [blockPathOfSubset, Bool.true_eq_false, and_false, ↓reduceIte, pathYSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have ht_nr := hno t
    cases hrt : ρ t with
    | stay => simp
    | advance => simp
    | resetPenult => simp [hrt] at ht_nr
    | resetLast => simp [hrt] at ht_nr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcond
    obtain ⟨⟨hD1, hlast_r⟩, hrun⟩ := hcond
    have hsp : List.ofFn ρ =
        (List.ofFn fun u : Fin (D₁ - 1) => ρ ⟨u.1, by omega⟩) ++ [ρ ⟨D₁ - 1, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
      simp only [List.length_ofFn] at h1
      rw [List.getElem_ofFn]
      by_cases hi : i < D₁ - 1
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      · have hie : i = D₁ - 1 := by omega
        subst hie
        rw [List.getElem_append_right (by simp)]; simp
    rw [hsp, stepOneRunState_append] at hrun
    cases hmid : stepOneRunState hs ⟨0, by omega⟩
        (List.ofFn fun u : Fin (D₁ - 1) => ρ ⟨u.1, by omega⟩) with
    | none => simp [hmid] at hrun
    | some p =>
      rw [hmid] at hrun; simp only [stepOneRunState_cons, stepOneRunState_nil] at hrun
      have hcnt := hcount_noReset ⟨0, by omega⟩ p
        (List.ofFn fun u : Fin (D₁ - 1) => ρ ⟨u.1, by omega⟩)
        (fun k hk => by
          rw [List.mem_ofFn] at hk; obtain ⟨u, rfl⟩ := hk
          exact hnr ⟨u.1, by omega⟩ (by dsimp; omega))
        hmid
      have hcPre := hcount_eq_card (D₁ - 1) (by omega) (fun t ht => hnr t (by omega))
      dsimp at hcnt
      have hfilt_pre :
          (Finset.univ.filter fun u : Fin D₁ => u.1 < D₁ - 1 ∧ u ∈ pathYSet ρ) =
            (pathYSet ρ).erase ⟨D₁ - 1, by omega⟩ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨hlt, hy⟩ => ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hy⟩,
          fun ⟨hne, hy⟩ => ⟨by have : u.1 ≠ D₁ - 1 := fun h => hne (Fin.ext h); omega, hy⟩⟩
      rw [hfilt_pre] at hcPre
      have hcard : #(pathYSet ρ) = s - 1 := by
        cases hkl : ρ ⟨D₁ - 1, by omega⟩ with
        | stay => simp [hkl] at hlast_r
        | advance => simp [hkl] at hlast_r
        | resetPenult =>
          rw [hkl] at hrun; simp only [stepOneNext_resetPenult] at hrun
          split_ifs at hrun with hp2
          have hmem : (⟨D₁ - 1, by omega⟩ : Fin D₁) ∈ pathYSet ρ := by simp [pathYSet, hkl]
          have := Finset.card_erase_add_one hmem
          omega
        | resetLast =>
          rw [hkl] at hrun; simp only [stepOneNext_resetLast] at hrun
          split_ifs at hrun with hp1
          have hnot : (⟨D₁ - 1, by omega⟩ : Fin D₁) ∉ pathYSet ρ := by simp [pathYSet, hkl]
          rw [Finset.erase_eq_of_notMem hnot] at hcPre
          omega
      refine ⟨hcard, ?_⟩
      funext t
      by_cases hlast_t : t.1 + 1 = D₁
      · have hlt_D1 : D₁ - 1 < D₁ := Nat.sub_lt hD1 Nat.one_pos
        have ht_eq : t = ⟨D₁ - 1, hlt_D1⟩ := Fin.ext (by dsimp; omega)
        rw [ht_eq]
        have hcond_last : (⟨D₁ - 1, hlt_D1⟩ : Fin D₁).1 + 1 = D₁ ∧ false = false :=
          ⟨by dsimp; omega, rfl⟩
        simp only [blockPathOfSubset, hcond_last, ↓reduceIte,
          pathYSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hkl : ρ ⟨D₁ - 1, hlt_D1⟩ with
        | stay => simp [hkl] at hlast_r
        | advance => simp [hkl] at hlast_r
        | resetPenult => simp
        | resetLast => simp
      · have ht_nr := hnr t (by omega)
        simp only [blockPathOfSubset, hlast_t, false_and, ↓reduceIte,
          pathYSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hrt : ρ t with
        | stay => simp
        | advance => simp
        | resetPenult => simp [hrt] at ht_nr
        | resetLast => simp [hrt] at ht_nr

/-- Single-block characterization: sum over valid single-block paths equals
`∑_{|I| = s - 1} c_I(l) · ξ_I`. -/
theorem singleBlock_sum_eq_subset_sum {K : Type*} [CommSemiring K] {n s D₁ : ℕ}
    (hs : 2 ≤ s) (l : List (Fin n)) (hlen : l.length = D₁) (isFinal : Bool) :
    (∑ ρ : Fin D₁ → StepOneKind,
      if (∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ t).isReset = false) ∧
         (if isFinal then
            (∀ t : Fin D₁, (ρ t).isReset = false) ∧
            stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩
          else
            (∃ _ : 0 < D₁, (ρ ⟨D₁ - 1, by omega⟩).isReset = true) ∧
            stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨0, by omega⟩) then
        stepOnePathMonomial K hs ⟨0, by omega⟩ l (List.ofFn ρ)
      else 0) =
    ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
      subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 l hlen •
        FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
          (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun ρ hρ =>
      ⟨pathYSet ρ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (valid_blockPath_eq_of_subset hs isFinal ρ
          (Finset.mem_filter.mp hρ).2.1 (Finset.mem_filter.mp hρ).2.2).1⟩⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun ρ₁ hρ₁ ρ₂ hρ₂ heq => by
      have h1 := (valid_blockPath_eq_of_subset hs isFinal ρ₁
        (Finset.mem_filter.mp hρ₁).2.1 (Finset.mem_filter.mp hρ₁).2.2).2
      have h2 := (valid_blockPath_eq_of_subset hs isFinal ρ₂
        (Finset.mem_filter.mp hρ₂).2.1 (Finset.mem_filter.mp hρ₂).2.2).2
      have hset : pathYSet ρ₁ = pathYSet ρ₂ := congrArg Subtype.val heq
      rw [h1, h2, hset])
    (fun I _ => by
      have hcard := (Finset.mem_powersetCard.mp I.2).2
      have hv := (blockPath_valid_and_monomial (K := K) hs l hlen isFinal I.1 hcard).1
      refine ⟨blockPathOfSubset I.1 isFinal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
      apply Subtype.ext
      ext t
      dsimp only
      rw [pathYSet, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, blockPathOfSubset]
      by_cases ht : t ∈ I.1 <;> by_cases hlast : t.1 + 1 = D₁ ∧ isFinal = false <;>
        simp [ht, hlast])
    (fun ρ hρ => by
      obtain ⟨hcard, hρeq⟩ := valid_blockPath_eq_of_subset hs isFinal ρ
        (Finset.mem_filter.mp hρ).2.1 (Finset.mem_filter.mp hρ).2.2
      conv_lhs => rw [hρeq]
      exact (blockPath_valid_and_monomial (K := K) hs l hlen isFinal (pathYSet ρ) hcard).2)

end Papers.arxiv_2411_06569

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Bruce Fang, Pico Gilman, Raul
   Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang, "A
   closed formula for linear recurrences with constant coefficients", arXiv:2408.12660v3,
   https://arxiv.org/abs/2408.12660v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12660.Defs
import Mathlib.Data.Finset.Sort

/-!
# Combinatorial Equivalence of the Closed and Recursive Formulas for `\kappa_{r,i}`

This module proves the combinatorial equivalence between the explicit subset-sum formula
`closedKappa` (`\eqref{subset_formula_kappa}`) and the recursive sequence `closedKappaRec`
(`\eqref{kappa_recurrence}`), corresponding to lines 445-466 of the source paper, together with
the `i = 1` specialization (eq. (161)).

## Main declarations

* `Papers.«arxiv-2408.12660».kappaSubsets_succ`: recursive decomposition of `kappaSubsets (i + 1)`
  by the second-largest element `v - 1`.
* `Papers.«arxiv-2408.12660».sort_insert_of_lt`: appending an upper bound `i` to a sorted finset.
* `Papers.«arxiv-2408.12660».closedKappaTerm_insert_of_mem_kappaSubsets`: multiplicative recursion
  for `closedKappaTerm` upon inserting a new maximum `i`.
* `Papers.«arxiv-2408.12660».closedKappa_one`: explicit simplification of `closedKappa E c r 1`.
* `Papers.«arxiv-2408.12660».closedKappa_succ`: `closedKappa` satisfies the `closedKappaRec`
  recurrence relation over `[CharZero K]`.
* `Papers.«arxiv-2408.12660».closedKappa_eq_closedKappaRec`: equivalence of `closedKappa` and
  `closedKappaRec` for `1 ≤ i ≤ E.charPoly.rootMultiplicity r` over `[CharZero K]`.

## Source correspondence

* Eq. (161): `Papers.«arxiv-2408.12660».closedKappa_one`.
* Proof of `Theorem \ref{main_theorem}`, eqs. (455)-(466):
  `Papers.«arxiv-2408.12660».kappaSubsets_succ`,
  `Papers.«arxiv-2408.12660».closedKappaTerm_insert_of_mem_kappaSubsets`,
  `Papers.«arxiv-2408.12660».closedKappa_succ`,
  `Papers.«arxiv-2408.12660».closedKappa_eq_closedKappaRec`.
-/

public section

namespace Papers.arxiv_2408_12660

open Finset

section SubsetDecomposition

/-- Every subset in `kappaSubsets v` is nonempty. -/
theorem kappaSubsets_nonempty {v : ℕ} {T : Finset ℕ} (hT : T ∈ kappaSubsets v) :
    T.Nonempty :=
  ⟨v - 1, (mem_kappaSubsets.mp hT).2⟩

/-- Any element of `T ∈ kappaSubsets v` is strictly less than `i` whenever `v ≤ i`. -/
theorem lt_of_mem_kappaSubsets {v i : ℕ} (hvi : v ≤ i) {T : Finset ℕ} (hT : T ∈ kappaSubsets v)
    {x : ℕ} (hx : x ∈ T) : x < i :=
  lt_of_lt_of_le (Finset.mem_range.mp ((mem_kappaSubsets.mp hT).1 hx)) hvi

/-- For `v ≤ i`, `i` does not belong to any `T ∈ kappaSubsets v`. -/
theorem notMem_of_mem_kappaSubsets {v i : ℕ} (hvi : v ≤ i) {T : Finset ℕ}
    (hT : T ∈ kappaSubsets v) : i ∉ T :=
  fun hi ↦ (lt_of_mem_kappaSubsets hvi hT hi).false

/-- The maximum element of any `T ∈ kappaSubsets v` (`1 ≤ v`) is `v - 1`. -/
theorem max'_eq_of_mem_kappaSubsets {v : ℕ} (hv : 1 ≤ v) {T : Finset ℕ} (hT : T ∈ kappaSubsets v)
    (hne : T.Nonempty) : T.max' hne = v - 1 := by
  refine le_antisymm ?_ (Finset.le_max' T (v - 1) (mem_kappaSubsets.mp hT).2)
  refine Finset.max'_le T hne (v - 1) fun x hx ↦ ?_
  have hxv : x < v := Finset.mem_range.mp ((mem_kappaSubsets.mp hT).1 hx)
  omega

/-- For `v ≤ i`, `insert i` is injective on `kappaSubsets v`. -/
theorem insert_injOn_kappaSubsets {v i : ℕ} (hvi : v ≤ i) :
    Set.InjOn (insert i) (kappaSubsets v : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have hi₁ : i ∉ T₁ := notMem_of_mem_kappaSubsets hvi hT₁
  have hi₂ : i ∉ T₂ := notMem_of_mem_kappaSubsets hvi hT₂
  have herase := congrArg (fun S : Finset ℕ ↦ S.erase i) heq
  simpa only [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using herase

/-- The image families `(kappaSubsets v).image (insert i)` are pairwise disjoint across
`v ∈ Finset.Ico 1 (i + 1)`. -/
theorem pairwiseDisjoint_image_insert_kappaSubsets (i : ℕ) :
    (Finset.Ico 1 (i + 1) : Set ℕ).PairwiseDisjoint
      fun v ↦ (kappaSubsets v).image (insert i) := by
  intro v₁ hv₁ v₂ hv₂ hne
  rw [Finset.coe_Ico, Set.mem_Ico] at hv₁ hv₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  rcases Finset.mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
  rcases Finset.mem_image.mp hS₂ with ⟨T₂, hT₂, hEq⟩
  have hi₁ : i ∉ T₁ := notMem_of_mem_kappaSubsets (by omega) hT₁
  have hi₂ : i ∉ T₂ := notMem_of_mem_kappaSubsets (by omega) hT₂
  have hTeq : T₁ = T₂ := by
    have herase := congrArg (fun S : Finset ℕ ↦ S.erase i) hEq
    simpa only [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using herase.symm
  subst hTeq
  have hne₁ : T₁.Nonempty := kappaSubsets_nonempty hT₁
  have hm₁ : T₁.max' hne₁ = v₁ - 1 := max'_eq_of_mem_kappaSubsets hv₁.1 hT₁ hne₁
  have hm₂ : T₁.max' hne₁ = v₂ - 1 := max'_eq_of_mem_kappaSubsets hv₂.1 hT₂ hne₁
  exact hne (by omega)

/-- The singleton `{i}` does not appear in the `biUnion` of `(kappaSubsets v).image (insert i)`
over `v ∈ Finset.Ico 1 (i + 1)`. -/
theorem singleton_notMem_biUnion_kappaSubsets (i : ℕ) :
    {i} ∉ (Finset.Ico 1 (i + 1)).biUnion fun v ↦ (kappaSubsets v).image (insert i) := by
  intro hmem
  rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, himg⟩
  rw [Finset.mem_Ico] at hv
  rcases Finset.mem_image.mp himg with ⟨T, hT, hEq⟩
  have hvmem : v - 1 ∈ ({i} : Finset ℕ) := by
    rw [← hEq]
    exact Finset.mem_insert_of_mem (mem_kappaSubsets.mp hT).2
  rw [Finset.mem_singleton] at hvmem
  omega

/-- Disjointness of `{{i}}` from the `biUnion` over `v ∈ Finset.Ico 1 (i + 1)` in
`kappaSubsets (i + 1)`. -/
theorem disjoint_singleton_biUnion_kappaSubsets (i : ℕ) :
    Disjoint ({{i}} : Finset (Finset ℕ))
      ((Finset.Ico 1 (i + 1)).biUnion fun v ↦ (kappaSubsets v).image (insert i)) :=
  Finset.disjoint_singleton_left.mpr (singleton_notMem_biUnion_kappaSubsets i)

/-- Recursive decomposition of `kappaSubsets (i + 1)`: a subset `S ⊆ {0, ..., i}` with `i ∈ S`
is either `{i}` or `insert i T` for a unique `v ∈ Ico 1 (i + 1)` and `T ∈ kappaSubsets v`. -/
theorem kappaSubsets_succ (i : ℕ) :
    kappaSubsets (i + 1) =
      insert {i} ((Finset.Ico 1 (i + 1)).biUnion fun v ↦ (kappaSubsets v).image (insert i)) := by
  ext S
  simp only [mem_kappaSubsets, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨hS_sub, hiS⟩
    by_cases hT_empty : S.erase i = ∅
    · left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        exact Finset.notMem_empty x (hT_empty ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)
      · rintro rfl
        exact hiS
    · right
      have hne : (S.erase i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
      let m := (S.erase i).max' hne
      have hm_mem : m ∈ S.erase i := Finset.max'_mem _ hne
      have hm_ne : m ≠ i := (Finset.mem_erase.mp hm_mem).1
      have hm_lt : m < i + 1 := Finset.mem_range.mp (hS_sub (Finset.mem_erase.mp hm_mem).2)
      refine ⟨m + 1, ⟨by omega, by omega⟩, S.erase i, ?_, Finset.insert_erase hiS⟩
      rw [Nat.add_sub_cancel]
      refine ⟨fun x hx ↦ ?_, hm_mem⟩
      rw [Finset.mem_range]
      have hxle : x ≤ m := Finset.le_max' _ x hx
      omega
  · rintro (rfl | ⟨v, hv, T, hT, rfl⟩)
    · refine ⟨fun x hx ↦ ?_, Finset.mem_singleton_self i⟩
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_range]
      omega
    · refine ⟨fun x hx ↦ ?_, Finset.mem_insert_self i T⟩
      rw [Finset.mem_range]
      rcases Finset.mem_insert.mp hx with hxi | hxT
      · omega
      · have hlt : x < i := lt_of_lt_of_le (Finset.mem_range.mp (hT.1 hxT)) (by omega)
        omega

end SubsetDecomposition

section SortedInsertion

/-- Inserting a strict upper bound `i` into `T` appends `i` to the end of `T.sort (· ≤ ·)`. -/
theorem sort_insert_of_lt {α : Type*} [LinearOrder α] {T : Finset α} {i : α}
    (h : ∀ x ∈ T, x < i) :
    (insert i T).sort (· ≤ ·) = T.sort (· ≤ ·) ++ [i] := by
  have hi_not_sort : i ∉ T.sort (· ≤ ·) := by
    intro hi
    rw [Finset.mem_sort] at hi
    exact (h i hi).false
  have hnodup : (T.sort (· ≤ ·) ++ [i]).Nodup := by
    rw [List.nodup_append]
    refine ⟨T.sort_nodup (· ≤ ·), List.nodup_singleton i, fun x hx₁ b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    rintro rfl
    exact hi_not_sort (hb ▸ hx₁)
  have htoFinset : (T.sort (· ≤ ·) ++ [i]).toFinset = insert i T := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_sort,
      Finset.mem_insert]
    tauto
  have hpair : (T.sort (· ≤ ·) ++ [i]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨T.pairwise_sort (· ≤ ·), List.pairwise_singleton _ i, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    rw [Finset.mem_sort] at ha
    exact (h a ha).le
  rw [← htoFinset]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

private lemma zip_tail_append_singleton {α : Type*} (d₁ : α) (rest : List α) (i : α) :
    ((d₁ :: (rest ++ [i])).zip (rest ++ [i])) =
      ((d₁ :: rest).zip rest) ++
        [((d₁ :: rest).getLast (List.cons_ne_nil d₁ rest), i)] := by
  induction rest generalizing d₁ with
  | nil => simp
  | cons d₂ rest' ih =>
    simp only [List.cons_append, List.zip_cons_cons,
      List.getLast_cons (List.cons_ne_nil d₂ rest')]
    congr 1
    exact ih d₂

private lemma getLast_sort_eq_max' {T : Finset ℕ} (hT : T.Nonempty) :
    (T.sort (· ≤ ·)).getLast
      (by simp only [ne_eq, ← List.length_eq_zero_iff, Finset.length_sort]
          exact Finset.card_pos.mpr hT |>.ne') = T.max' hT := by
  rw [List.getLast_eq_getElem, Finset.max'_eq_sorted_last]

end SortedInsertion

section KappaCombinatoricsProofs

variable {K : Type*} [Field K]

/-- Multiplicative recursion for `closedKappaTerm` when inserting a new maximum `i` onto
`T ∈ kappaSubsets v` (`1 ≤ v ≤ i`). -/
theorem closedKappaTerm_insert_of_mem_kappaSubsets
    (E : LinearRecurrence K) (c : ℕ → K) (r : K)
    {v i : ℕ} (hv : 1 ≤ v) (hvi : v ≤ i) {T : Finset ℕ} (hT : T ∈ kappaSubsets v) :
    closedKappaTerm E c r (insert i T) =
      closedKappaTerm E c r T * closedKappaStep E r (v - 1) i := by
  have hne : T.Nonempty := kappaSubsets_nonempty hT
  have hsort_ne : T.sort (· ≤ ·) ≠ [] := by
    simp only [ne_eq, ← List.length_eq_zero_iff, Finset.length_sort]
    exact (Finset.card_pos.mpr hne).ne'
  obtain ⟨d₁, rest, hsort_eq⟩ := List.exists_cons_of_ne_nil hsort_ne
  have hlt : ∀ x ∈ T, x < i := fun x hx ↦ lt_of_mem_kappaSubsets hvi hT hx
  have hsort_ins : (insert i T).sort (· ≤ ·) = d₁ :: (rest ++ [i]) := by
    rw [sort_insert_of_lt hlt, hsort_eq, List.cons_append]
  have hlast : (d₁ :: rest).getLast (List.cons_ne_nil d₁ rest) = v - 1 := by
    have h1 := getLast_sort_eq_max' hne
    have h2 : (d₁ :: rest).getLast (List.cons_ne_nil d₁ rest) =
        (T.sort (· ≤ ·)).getLast hsort_ne := by
      simp only [hsort_eq]
    rw [h2, h1]
    exact max'_eq_of_mem_kappaSubsets hv hT hne
  rw [closedKappaTerm_def, hsort_ins, closedKappaTerm_def, hsort_eq]
  simp only [zip_tail_append_singleton, hlast, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Weighted version of `closedKappaTerm_insert_of_mem_kappaSubsets` including
`normFactorN E r ^ card`. -/
theorem normFactorN_pow_mul_closedKappaTerm_insert
    (E : LinearRecurrence K) (c : ℕ → K) (r : K)
    {v i : ℕ} (hv : 1 ≤ v) (hvi : v ≤ i) {T : Finset ℕ} (hT : T ∈ kappaSubsets v) :
    normFactorN E r ^ (insert i T).card * closedKappaTerm E c r (insert i T) =
      normFactorN E r * (normFactorN E r ^ T.card * closedKappaTerm E c r T) *
        closedKappaStep E r (v - 1) i := by
  have hi_not : i ∉ T := notMem_of_mem_kappaSubsets hvi hT
  rw [Finset.card_insert_of_notMem hi_not, pow_succ,
    closedKappaTerm_insert_of_mem_kappaSubsets E c r hv hvi hT]
  ring

/-- Leading-coefficient specialization of `closedKappa` at `i = 1`. -/
theorem closedKappa_one (E : LinearRecurrence K) (c : ℕ → K) (r : K) :
    closedKappa E c r 1 =
      (normFactorN E r / ((E.charPoly.rootMultiplicity r - 1).factorial : K)) *
        ∑ k ∈ Finset.range E.order, c k * rootCoeffS E r k 0 := by
  rw [closedKappa_def, kappaSubsets_one, Finset.sum_singleton]
  simp only [Finset.card_singleton, pow_one, closedKappaTerm_singleton, tsub_self, pow_zero]
  ring

/-- Decomposition of the subset sum `∑ T ∈ kappaSubsets (i + 1), N_r ^ |T| * Π(T)`. -/
theorem sum_kappaSubsets_succ (E : LinearRecurrence K) (c : ℕ → K) (r : K) (i : ℕ) :
    ∑ T ∈ kappaSubsets (i + 1), normFactorN E r ^ T.card * closedKappaTerm E c r T =
      normFactorN E r *
        (∑ k ∈ Finset.range E.order, c k * rootCoeffS E r k i +
          ∑ v ∈ Finset.Ico 1 (i + 1),
            (∑ T ∈ kappaSubsets v, normFactorN E r ^ T.card * closedKappaTerm E c r T) *
              closedKappaStep E r (v - 1) i) := by
  rw [kappaSubsets_succ, Finset.sum_insert (singleton_notMem_biUnion_kappaSubsets i),
    Finset.sum_biUnion (pairwiseDisjoint_image_insert_kappaSubsets i)]
  have hhead :
      normFactorN E r ^ ({i} : Finset ℕ).card * closedKappaTerm E c r {i} =
        normFactorN E r * ∑ k ∈ Finset.range E.order, c k * rootCoeffS E r k i := by
    simp only [Finset.card_singleton, pow_one, closedKappaTerm_singleton]
  have htail :
      ∑ v ∈ Finset.Ico 1 (i + 1),
        ∑ S ∈ (kappaSubsets v).image (insert i),
          normFactorN E r ^ S.card * closedKappaTerm E c r S =
      normFactorN E r *
        ∑ v ∈ Finset.Ico 1 (i + 1),
          (∑ T ∈ kappaSubsets v, normFactorN E r ^ T.card * closedKappaTerm E c r T) *
            closedKappaStep E r (v - 1) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_Ico] at hv
    rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦
      insert_injOn_kappaSubsets (by omega) hT₁ hT₂ heq)]
    have hinner :
        ∑ T ∈ kappaSubsets v,
          normFactorN E r ^ (insert i T).card * closedKappaTerm E c r (insert i T) =
        ∑ T ∈ kappaSubsets v,
          normFactorN E r *
            ((normFactorN E r ^ T.card * closedKappaTerm E c r T) *
              closedKappaStep E r (v - 1) i) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [normFactorN_pow_mul_closedKappaTerm_insert E c r hv.1 (by omega) hT, mul_assoc]
    rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hhead, htail, ← mul_add]

private lemma neg_one_zpow_sub_one (v : ℕ) (hv : 1 ≤ v) :
    (-1 : K) ^ (((v - 1 : ℕ) : ℤ) - 1) = -((-1 : K) ^ (v - 1)) := by
  rcases Nat.exists_eq_add_of_le' hv with ⟨w, rfl⟩
  cases w with
  | zero => simp
  | succ u =>
    have hexp : (((u + 1 + 1 - 1 : ℕ) : ℤ) - 1) = (u : ℤ) := by omega
    rw [hexp, zpow_natCast]
    have hpow : u + 1 + 1 - 1 = u + 1 := by omega
    rw [hpow, pow_succ]
    ring

private lemma kappaSum_mul_step_eq [CharZero K]
    (E : LinearRecurrence K) (c : ℕ → K) (r : K) {v : ℕ} (hv : 1 ≤ v) (i : ℕ) :
    (∑ T ∈ kappaSubsets v, normFactorN E r ^ T.card * closedKappaTerm E c r T) *
        closedKappaStep E r (v - 1) i =
      -closedKappa E c r v *
        ∑ k ∈ Finset.range E.order,
          (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k * rootCoeffS E r k i := by
  rw [closedKappa_def, closedKappaStep_def]
  set m := E.charPoly.rootMultiplicity r
  set S_v := ∑ T ∈ kappaSubsets v, normFactorN E r ^ T.card * closedKappaTerm E c r T
  have hsub : m - 1 - (v - 1) = m - v := by omega
  have hfac_ne : ((m - v).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - v))
  have hsign_sq : ((-1 : K) ^ (v - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  simp_rw [hsub, neg_one_zpow_sub_one v hv, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcoeff :
      S_v * (-((-1 : K) ^ (v - 1)) * ((m - v).factorial : K))⁻¹ =
        -((-1 : K) ^ (v - 1) * ((m - v).factorial : K)⁻¹ * S_v) := by
    have hsign_ne : (-1 : K) ^ (v - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    field_simp [hfac_ne, hsign_ne]
    rw [hsign_sq, mul_one]
  calc
    S_v * ((∑ k ∈ Finset.range E.order, (k : K) ^ (m - v) * r ^ k * rootCoeffS E r k i) *
        (-((-1 : K) ^ (v - 1)) * ((m - v).factorial : K))⁻¹)
      = (S_v * (-((-1 : K) ^ (v - 1)) * ((m - v).factorial : K))⁻¹) *
          ∑ k ∈ Finset.range E.order, (k : K) ^ (m - v) * r ^ k * rootCoeffS E r k i := by ring
    _ = -((-1 : K) ^ (v - 1) * ((m - v).factorial : K)⁻¹ * S_v) *
          ∑ k ∈ Finset.range E.order, (k : K) ^ (m - v) * r ^ k * rootCoeffS E r k i := by
        rw [hcoeff]

/-- `closedKappa` satisfies the recurrence relation `closedKappaRec_succ` over `[CharZero K]`. -/
theorem closedKappa_succ [CharZero K] (E : LinearRecurrence K) (c : ℕ → K) (r : K) (i : ℕ) :
    closedKappa E c r (i + 1) =
      ((-1 : K) ^ i * normFactorN E r /
          ((E.charPoly.rootMultiplicity r - (i + 1)).factorial : K)) *
        ∑ k ∈ Finset.range E.order,
          (c k - ∑ v ∈ Finset.Ico 1 (i + 1),
            closedKappa E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
          rootCoeffS E r k i := by
  rw [closedKappa_def, Nat.add_sub_cancel, sum_kappaSubsets_succ]
  have hsum_v :
      ∑ v ∈ Finset.Ico 1 (i + 1),
        (∑ T ∈ kappaSubsets v, normFactorN E r ^ T.card * closedKappaTerm E c r T) *
          closedKappaStep E r (v - 1) i =
      -∑ k ∈ Finset.range E.order,
        (∑ v ∈ Finset.Ico 1 (i + 1),
          closedKappa E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
        rootCoeffS E r k i := by
    calc
      ∑ v ∈ Finset.Ico 1 (i + 1),
          (∑ T ∈ kappaSubsets v, normFactorN E r ^ T.card * closedKappaTerm E c r T) *
            closedKappaStep E r (v - 1) i
        = ∑ v ∈ Finset.Ico 1 (i + 1),
            -closedKappa E c r v *
              ∑ k ∈ Finset.range E.order,
                (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k * rootCoeffS E r k i := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          exact kappaSum_mul_step_eq E c r (Finset.mem_Ico.mp hv).1 i
      _ = -∑ v ∈ Finset.Ico 1 (i + 1),
            ∑ k ∈ Finset.range E.order,
              (closedKappa E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
                rootCoeffS E r k i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [neg_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = -∑ k ∈ Finset.range E.order,
            (∑ v ∈ Finset.Ico 1 (i + 1),
              closedKappa E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
            rootCoeffS E r k i := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
  have hsum_k :
      ∑ k ∈ Finset.range E.order, c k * rootCoeffS E r k i +
        (-∑ k ∈ Finset.range E.order,
          (∑ v ∈ Finset.Ico 1 (i + 1),
            closedKappa E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
          rootCoeffS E r k i) =
      ∑ k ∈ Finset.range E.order,
        (c k - ∑ v ∈ Finset.Ico 1 (i + 1),
          closedKappa E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
        rootCoeffS E r k i := by
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_v, hsum_k]
  ring

/-- Combinatorial equivalence of `closedKappa` and `closedKappaRec` for
`1 ≤ i ≤ E.charPoly.rootMultiplicity r` over `[CharZero K]`. -/
theorem closedKappa_eq_closedKappaRec [CharZero K]
    (E : LinearRecurrence K) (c : ℕ → K) (r : K) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ E.charPoly.rootMultiplicity r) :
    closedKappa E c r i = closedKappaRec E c r i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => omega
    | succ n =>
      rw [closedKappa_succ, closedKappaRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_Ico] at hv
      rw [ih v hv.2 hv.1 (by omega)]

end KappaCombinatoricsProofs

end Papers.arxiv_2408_12660

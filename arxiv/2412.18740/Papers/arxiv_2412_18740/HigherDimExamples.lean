module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18740.LowDimAbundance

/-!
# Higher-Dimensional Counterexamples, Minimality Bounds, and Failure of Elementary Covers

Formalization of Section 3.5 Examples `\label{counterExHigherDim}` and `\label{keyExample}` of
Cory H. Colbert, *Chain Conditions and Optimal Elements in Generalized Union-Closed Families of
Sets* (`arXiv:2412.18740`), with general minimality bounds for optimal non-abundant elements.

## Main declarations

- `higherDimCounterExFamily`, `mem_higherDimCounterExFamily_iff_ne_singleton_zero`,
  `krullDim_higherDimCounterExFamily`, `isOptimal_higherDimCounterExFamily_zero`,
  `not_isAbundant_higherDimCounterExFamily_zero`, `ncard_higherDimCounterExFamily`.
- `three_le_cardinal_containingSubfamily_of_isOptimal_not_isAbundant`,
  `four_le_cardinal_avoidingSubfamily_of_isOptimal_not_isAbundant`,
  `seven_le_cardinal_of_isOptimal_not_isAbundant`,
  `three_le_cardinal_sUnion_of_isOptimal_not_isAbundant`,
  `three_le_krullDim_of_isOptimal_not_isAbundant` (plus `ℱ.Finite` `ncard` corollaries).
- `keyExampleFamily`, `ncard_keyExampleFamily`, `krullDim_keyExampleFamily`,
  `isOptimal_keyExampleFamily`, `isAbundant_keyExampleFamily`,
  `not_isElemCover_keyExampleFamily_zero`,
  `forall_exists_avoidingSubfamily_no_elemCover_keyExampleFamily`.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 3.5 `\label{counterExHigherDim}`
  (lines 363–386) and `\label{keyExample}` (lines 388–437).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private lemma subtype_lt_of_ssubset {α : Type*} {ℱ : Set (Set α)} {A B : Set α}
    {hA : A ∈ ℱ} {hB : B ∈ ℱ} (hsub : A ⊆ B) (hne : A ≠ B) :
    (⟨A, hA⟩ : ℱ) < ⟨B, hB⟩ :=
  Subtype.mk_lt_mk.mpr (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

private lemma krullDim_le_of_ncard_bounds {n k m : ℕ} {ℱ : Set (Set (Fin n))}
    (hmin : ∀ A ∈ ℱ, k ≤ A.ncard) (hmax : ∀ A ∈ ℱ, A.ncard ≤ m) :
    Order.krullDim ℱ ≤ ((m - k : ℕ) : WithBot ℕ∞) := by
  refine iSup_le fun p ↦ ?_
  have hstep : ∀ i : Fin (p.length + 1), k + i.1 ≤ (p i).1.ncard := by
    intro i
    induction i using Fin.induction with
    | zero => exact hmin (p 0).1 (p 0).2
    | succ j ih =>
        have hlt : (p j.castSucc).1.ncard < (p j.succ).1.ncard :=
          Set.ncard_lt_ncard (p.strictMono j.castSucc_lt_succ) (Set.toFinite _)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  have hlast := hstep (Fin.last p.length)
  have htop := hmax (p (Fin.last p.length)).1 (p (Fin.last p.length)).2
  have hlen : p.length ≤ m - k := by simp at hlast; lia
  exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hlen)

section HigherDimCounterexample

/-- Dimension-three separating union-closed family
`{∅, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}}` on `Fin 3` (`0 ↔ 1, 1 ↔ 2, 2 ↔ 3`) in which `0`
is optimal yet not abundant. -/
def higherDimCounterExFamily : Set (Set (Fin 3)) :=
  {∅, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}}

theorem higherDimCounterExFamily_def :
    higherDimCounterExFamily = {∅, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} := by rfl

@[simp, grind =]
theorem mem_higherDimCounterExFamily {A : Set (Fin 3)} :
    A ∈ higherDimCounterExFamily ↔
      A = ∅ ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨ A = {1, 2} ∨ A = {0, 2} ∨ A = {0, 1, 2} := by
  simp [higherDimCounterExFamily]

/-- A subset `A : Set (Fin 3)` belongs to `higherDimCounterExFamily` iff `A ≠ {0}`. -/
theorem mem_higherDimCounterExFamily_iff_ne_singleton_zero {A : Set (Fin 3)} :
    A ∈ higherDimCounterExFamily ↔ A ≠ {0} := by
  constructor
  · rintro hA rfl
    rcases mem_higherDimCounterExFamily.mp hA with h | h | h | h | h | h | h <;>
      · simp only [Set.ext_iff, mem_empty_iff_false, mem_insert_iff, mem_singleton_iff] at h
        revert h; decide
  · intro hne; classical
    let s := Finset.univ.filter (· ∈ A)
    have hs : (s : Set (Fin 3)) = A := by ext; simp [s]
    have hne' : s ≠ ({0} : Finset (Fin 3)) := fun h ↦ hne (by rw [← hs, h, Finset.coe_singleton])
    have hdec : ∀ t : Finset (Fin 3), t ≠ {0} →
        t = ∅ ∨ t = {1} ∨ t = {2} ∨ t = {0, 1} ∨ t = {1, 2} ∨ t = {0, 2} ∨ t = {0, 1, 2} := by
      decide
    rcases hdec s hne' with h | h | h | h | h | h | h <;>
      · have h' := congrArg ((↑) : Finset (Fin 3) → Set (Fin 3)) h
        rw [hs] at h'
        simp only [Finset.coe_empty, Finset.coe_insert, Finset.coe_singleton] at h'
        simp [h']

@[simp]
theorem sUnion_higherDimCounterExFamily : ⋃₀ higherDimCounterExFamily = Set.univ := by
  ext z
  exact ⟨fun _ ↦ mem_univ z,
    fun _ ↦ mem_sUnion.mpr ⟨{0, 1, 2}, by simp, fin3_cases (by simp) (by simp) (by simp) z⟩⟩

/-- The family `higherDimCounterExFamily` is nontrivial. -/
theorem isNontrivialFamily_higherDimCounterExFamily :
    IsNontrivialFamily higherDimCounterExFamily := by
  rw [isNontrivialFamily_iff, sUnion_higherDimCounterExFamily]; exact ⟨0, mem_univ 0⟩

/-- The family `higherDimCounterExFamily` is separating. -/
theorem isSeparatingFamily_higherDimCounterExFamily :
    IsSeparatingFamily higherDimCounterExFamily := by
  rw [isSeparatingFamily_iff]
  intro x _ y _ hxy
  by_contra hne
  have hc_mem : ({y}ᶜ : Set (Fin 3)) ∈ higherDimCounterExFamily := by
    rw [mem_higherDimCounterExFamily_iff_ne_singleton_zero]
    intro heq
    have hc : ({y}ᶜ : Set (Fin 3)).ncard = ({0} : Set (Fin 3)).ncard := congrArg Set.ncard heq
    have hsum := Set.ncard_add_ncard_compl ({y} : Set (Fin 3))
    rw [ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    rw [ncard_singleton] at hc; lia
  have hx : ({y}ᶜ : Set (Fin 3)) ∈ containingSubfamily higherDimCounterExFamily x :=
    mem_containingSubfamily.mpr ⟨hc_mem, hne⟩
  rw [hxy, mem_containingSubfamily] at hx
  exact hx.2 rfl

/-- The family `higherDimCounterExFamily` is union-closed. -/
theorem isUnionClosed_higherDimCounterExFamily :
    IsUnionClosed higherDimCounterExFamily := by
  rw [isUnionClosed_def]
  intro A hA B hB
  rw [mem_higherDimCounterExFamily_iff_ne_singleton_zero] at hA hB ⊢
  intro hAB
  rcases (hAB ▸ mem_singleton 0 : (0 : Fin 3) ∈ A ∪ B) with h0A | h0B
  · exact hA (Subset.antisymm (hAB ▸ subset_union_left) (singleton_subset_iff.mpr h0A))
  · exact hB (Subset.antisymm (hAB ▸ subset_union_right) (singleton_subset_iff.mpr h0B))

/-- The family `higherDimCounterExFamily` has Krull dimension `3`. -/
theorem krullDim_higherDimCounterExFamily :
    Order.krullDim higherDimCounterExFamily = 3 := by
  refine le_antisymm ?_ ?_
  · exact krullDim_le_of_ncard_bounds (fun _ _ ↦ Nat.zero_le _) fun A _ ↦ by
      simpa using Set.ncard_le_ncard (subset_univ A) (Set.toFinite (Set.univ : Set (Fin 3)))
  · refine Order.le_krullDim_iff.mpr
      ⟨⟨3, ![⟨∅, by simp⟩, ⟨{1}, by simp⟩, ⟨{0, 1}, by simp⟩, ⟨{0, 1, 2}, by simp⟩],
        fin3_cases
          (subtype_lt_of_ssubset (empty_subset _) (by simp [Set.ext_iff]))
          (subtype_lt_of_ssubset (by rintro _ rfl; simp) (by
            simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide))
          (subtype_lt_of_ssubset (by rintro _ (rfl | rfl) <;> simp) (by
            simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide))⟩, rfl⟩

/-- In `higherDimCounterExFamily`, `0` is optimal. -/
theorem isOptimal_higherDimCounterExFamily_zero :
    IsOptimal higherDimCounterExFamily 0 := by
  refine isOptimal_iff.mpr ⟨sUnion_higherDimCounterExFamily ▸ mem_univ 0, fun y _ hsub ↦ ?_⟩
  have hy01 := mem_containingSubfamily.mp (hsub (by simp : ({0, 1} : Set (Fin 3)) ∈ _))
  have hy02 := mem_containingSubfamily.mp (hsub (by simp : ({0, 2} : Set (Fin 3)) ∈ _))
  have hy0 : y = 0 := by revert hy01 hy02; revert y; refine fin3_cases ?_ ?_ ?_ <;> simp
  rw [hy0]

/-- In `higherDimCounterExFamily`, `0` belongs to `3` of the `7` sets. -/
theorem ncard_containingSubfamily_higherDimCounterExFamily_zero :
    (containingSubfamily higherDimCounterExFamily 0).ncard = 3 := by
  have heq : containingSubfamily higherDimCounterExFamily 0 =
      {({0, 1} : Set (Fin 3)), {0, 2}, {0, 1, 2}} := by
    ext A; simp only [mem_containingSubfamily, mem_higherDimCounterExFamily, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨hA, h0A⟩ ↦ by rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at h0A ⊢,
      fun hA ↦ by rcases hA with rfl | rfl | rfl <;> simp⟩
  rw [heq]; repeat first
    | rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, Set.ext_iff, not_or]; decide)]
    | rw [ncard_singleton]

/-- In `higherDimCounterExFamily`, `4` sets avoid `0`. -/
theorem ncard_avoidingSubfamily_higherDimCounterExFamily_zero :
    (avoidingSubfamily higherDimCounterExFamily 0).ncard = 4 := by
  have heq : avoidingSubfamily higherDimCounterExFamily 0 =
      {(∅ : Set (Fin 3)), {1}, {2}, {1, 2}} := by
    ext A; simp only [mem_avoidingSubfamily, mem_higherDimCounterExFamily, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨hA, h0A⟩ ↦ by rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at h0A ⊢,
      fun hA ↦ by rcases hA with rfl | rfl | rfl | rfl <;> simp⟩
  rw [heq]; repeat first
    | rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, Set.ext_iff, not_or]; decide)]
    | rw [ncard_singleton]

/-- The family `higherDimCounterExFamily` has cardinality `7`. -/
theorem ncard_higherDimCounterExFamily : higherDimCounterExFamily.ncard = 7 := by
  rw [← containingSubfamily_union_avoidingSubfamily (ℱ := higherDimCounterExFamily) (x := 0),
    ncard_union_eq disjoint_containingSubfamily_avoidingSubfamily (Set.toFinite _) (Set.toFinite _),
    ncard_containingSubfamily_higherDimCounterExFamily_zero,
    ncard_avoidingSubfamily_higherDimCounterExFamily_zero]

/-- In `higherDimCounterExFamily`, `0` is not abundant. -/
theorem not_isAbundant_higherDimCounterExFamily_zero :
    ¬ IsAbundant higherDimCounterExFamily 0 := by
  rw [isAbundant_iff_ncard_of_finite (Set.toFinite _),
    ncard_higherDimCounterExFamily, ncard_containingSubfamily_higherDimCounterExFamily_zero]
  intro ⟨_, hle⟩; lia

/-- In `higherDimCounterExFamily`, `1` is abundant. -/
theorem isAbundant_higherDimCounterExFamily_one : IsAbundant higherDimCounterExFamily 1 :=
  isAbundant_of_singleton_mem isUnionClosed_higherDimCounterExFamily (by simp)

/-- In `higherDimCounterExFamily`, `2` is abundant. -/
theorem isAbundant_higherDimCounterExFamily_two : IsAbundant higherDimCounterExFamily 2 :=
  isAbundant_of_singleton_mem isUnionClosed_higherDimCounterExFamily (by simp)

end HigherDimCounterexample

section MinimalityBounds

variable {α : Type u} {ℱ : Set (Set α)}

/-- If `ℱ` is separating and union-closed and `x` is optimal yet not abundant in `ℱ`, then
`3 ≤ Cardinal.mk (containingSubfamily ℱ x)`. -/
theorem three_le_cardinal_containingSubfamily_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) {x : α} (hopt : IsOptimal ℱ x)
    (hnot : ¬ IsAbundant ℱ x) : 3 ≤ Cardinal.mk (containingSubfamily ℱ x) := by
  by_cases hfin : (containingSubfamily ℱ x).Finite
  · have hne : (containingSubfamily ℱ x).Nonempty :=
      containingSubfamily_nonempty.mpr hopt.mem_sUnion
    let M : Set α := ⋃₀ containingSubfamily ℱ x
    have hM_cont : M ∈ containingSubfamily ℱ x :=
      isUnionClosed_iff_sUnion_finite_nonempty.mp (hℱ.containingSubfamily x) Subset.rfl hfin hne
    obtain ⟨hM_mem, hxM⟩ := mem_containingSubfamily.mp hM_cont
    have hexQ : ∃ Q ∈ containingSubfamily ℱ x, Q ≠ M := by
      by_contra hall; push Not at hall
      have heq_sing : containingSubfamily ℱ x = {M} :=
        Set.ext fun Z ↦ ⟨fun hZ ↦ mem_singleton_iff.mpr (hall Z hZ),
          fun hZ ↦ mem_singleton_iff.mp hZ ▸ hM_cont⟩
      have hgt_one : (1 : Cardinal.{u}) < Cardinal.mk (avoidingSubfamily ℱ x) := by
        rw [← Cardinal.mk_singleton M, ← heq_sing]
        by_contra hle
        exact hnot (isAbundant_iff_cardinal_le.mpr ⟨hopt.mem_sUnion, not_lt.mp hle⟩)
      have hex_ne : ∃ A ∈ avoidingSubfamily ℱ x, A.Nonempty := by
        by_contra hno; push Not at hno
        have hle_one : Cardinal.mk (avoidingSubfamily ℱ x) ≤ 1 :=
          (Cardinal.mk_le_mk_of_subset fun A hA ↦ mem_singleton_iff.mpr (hno A hA)).trans
            (Cardinal.mk_singleton _).le
        exact not_le_of_gt hgt_one hle_one
      obtain ⟨A, hA, y, hyA⟩ := hex_ne
      obtain ⟨hA_mem, hxA⟩ := mem_avoidingSubfamily.mp hA
      have hAM_eq : A ∪ M = M := hall (A ∪ M)
        (mem_containingSubfamily.mpr ⟨hℱ.union_mem hA_mem hM_mem, mem_union_right _ hxM⟩)
      have hsub : containingSubfamily ℱ x ⊆ containingSubfamily ℱ y := fun Z hZ ↦
        (hall Z hZ).symm ▸ mem_containingSubfamily.mpr ⟨hM_mem, hAM_eq ▸ mem_union_left _ hyA⟩
      have hyU : y ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨A, hA_mem, hyA⟩
      exact hxA ((hsep.eq_of_containingSubfamily_eq hopt.mem_sUnion hyU
        (hopt.containingSubfamily_eq_of_subset hyU hsub)) ▸ hyA)
    obtain ⟨Q, hQ_cont, hQM⟩ := hexQ
    obtain ⟨hQ_mem, hxQ⟩ := mem_containingSubfamily.mp hQ_cont
    have hex_y : ∃ y ∈ Q, y ≠ x := by
      by_contra hno; push Not at hno
      have hsing : Q = {x} :=
        Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hno z hz))
          (singleton_subset_iff.mpr hxQ)
      exact hnot (isAbundant_of_singleton_mem hℱ (hsing ▸ hQ_mem))
    obtain ⟨y, hyQ, hyx⟩ := hex_y
    have hyU : y ∈ ⋃₀ ℱ := mem_sUnion.mpr ⟨Q, hQ_mem, hyQ⟩
    have hnot_sub : ¬ containingSubfamily ℱ x ⊆ containingSubfamily ℱ y := fun hsub ↦
      hyx (hsep.eq_of_containingSubfamily_eq hopt.mem_sUnion hyU
        (hopt.containingSubfamily_eq_of_subset hyU hsub)).symm
    obtain ⟨Q', hQ'_cont, hyQ'_not⟩ := not_subset.mp hnot_sub
    have hyQ' : y ∉ Q' := fun hy ↦
      hyQ'_not (mem_containingSubfamily.mpr ⟨(mem_containingSubfamily.mp hQ'_cont).1, hy⟩)
    have hsub3 : ({M, Q, Q'} : Set (Set α)) ⊆ containingSubfamily ℱ x := by
      rintro Z (rfl | rfl | rfl) <;> assumption
    have hncard3 : ({M, Q, Q'} : Set (Set α)).ncard = 3 := by
      rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hQM.symm, fun h ↦ hyQ' (h ▸ subset_sUnion_of_mem hQ_cont hyQ)⟩),
        ncard_pair fun (h : Q = Q') ↦ hyQ' (h ▸ hyQ)]
    simpa [← Set.cast_ncard hfin] using
      (Nat.cast_le (α := Cardinal.{u})).mpr (hncard3 ▸ Set.ncard_le_ncard hsub3 hfin)
  · have : Infinite (containingSubfamily ℱ x) := Set.Infinite.to_subtype hfin
    exact le_trans Cardinal.natCast_lt_aleph0.le (Cardinal.aleph0_le_mk _)

/-- If `ℱ` is separating and union-closed and `x` is optimal yet not abundant in `ℱ`, then
`4 ≤ Cardinal.mk (avoidingSubfamily ℱ x)`. -/
theorem four_le_cardinal_avoidingSubfamily_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) {x : α} (hopt : IsOptimal ℱ x)
    (hnot : ¬ IsAbundant ℱ x) : 4 ≤ Cardinal.mk (avoidingSubfamily ℱ x) := by
  have hlt : (3 : Cardinal.{u}) < Cardinal.mk (avoidingSubfamily ℱ x) := by
    refine lt_of_le_of_lt
      (three_le_cardinal_containingSubfamily_of_isOptimal_not_isAbundant hsep hℱ hopt hnot) ?_
    by_contra hle; exact hnot (isAbundant_iff_cardinal_le.mpr ⟨hopt.mem_sUnion, not_lt.mp hle⟩)
  by_cases hfin : Cardinal.mk (avoidingSubfamily ℱ x) < Cardinal.aleph0
  · obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hm, show (3 : Cardinal.{u}) = ((3 : ℕ) : Cardinal.{u}) from rfl, Nat.cast_lt] at hlt
    exact hm ▸ Nat.cast_le.mpr hlt
  · exact le_trans Cardinal.natCast_lt_aleph0.le (not_lt.mp hfin)

/-- If `ℱ` is separating and union-closed and has an optimal yet non-abundant element, then
`7 ≤ Cardinal.mk ℱ`. -/
theorem seven_le_cardinal_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) {x : α} (hopt : IsOptimal ℱ x)
    (hnot : ¬ IsAbundant ℱ x) : 7 ≤ Cardinal.mk ℱ := by
  have hsum : Cardinal.mk ℱ =
      Cardinal.mk (containingSubfamily ℱ x) + Cardinal.mk (avoidingSubfamily ℱ x) := by
    conv_lhs => rw [← containingSubfamily_union_avoidingSubfamily (ℱ := ℱ) (x := x)]
    exact Cardinal.mk_union_of_disjoint disjoint_containingSubfamily_avoidingSubfamily
  rw [hsum, show (7 : Cardinal.{u}) = ((3 + 4 : ℕ) : Cardinal.{u}) from rfl, Nat.cast_add]
  exact add_le_add
    (three_le_cardinal_containingSubfamily_of_isOptimal_not_isAbundant hsep hℱ hopt hnot)
    (four_le_cardinal_avoidingSubfamily_of_isOptimal_not_isAbundant hsep hℱ hopt hnot)

/-- If `ℱ` is separating and union-closed and has an optimal yet non-abundant element, then
`3 ≤ Cardinal.mk (⋃₀ ℱ)`. -/
theorem three_le_cardinal_sUnion_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) {x : α} (hopt : IsOptimal ℱ x)
    (hnot : ¬ IsAbundant ℱ x) : 3 ≤ Cardinal.mk (⋃₀ ℱ) := by
  have h7 := seven_le_cardinal_of_isOptimal_not_isAbundant hsep hℱ hopt hnot
  by_contra hlt; rw [not_le] at hlt
  have hfin_U : Finite (⋃₀ ℱ) :=
    Cardinal.lt_aleph0_iff_finite.mp (hlt.trans Cardinal.natCast_lt_aleph0)
  let _ : Fintype (⋃₀ ℱ) := Fintype.ofFinite (⋃₀ ℱ)
  have hcard_U : Fintype.card (⋃₀ ℱ) < 3 := by
    rwa [← Nat.cast_lt (α := Cardinal.{u}), ← Cardinal.mk_fintype (⋃₀ ℱ)]
  let f : ℱ → Set (⋃₀ ℱ) := fun A ↦ {y : ⋃₀ ℱ | y.1 ∈ A.1}
  have hf : Function.Injective f := by
    rintro ⟨A, hA⟩ ⟨B, hB⟩ hAB; apply Subtype.ext; ext z
    exact ⟨fun hz ↦ show (⟨z, mem_sUnion.mpr ⟨A, hA, hz⟩⟩ : ⋃₀ ℱ) ∈ f ⟨B, hB⟩ from hAB ▸ hz,
      fun hz ↦ show (⟨z, mem_sUnion.mpr ⟨B, hB, hz⟩⟩ : ⋃₀ ℱ) ∈ f ⟨A, hA⟩ from hAB.symm ▸ hz⟩
  have hle_pow : Cardinal.mk ℱ ≤ ((2 ^ Fintype.card (⋃₀ ℱ) : ℕ) : Cardinal.{u}) :=
    (Cardinal.mk_le_of_injective hf).trans_eq (by rw [Cardinal.mk_fintype, Fintype.card_set])
  have hpow : 2 ^ Fintype.card (⋃₀ ℱ) ≤ 4 :=
    (Nat.pow_le_pow_right (by lia) (by lia : Fintype.card (⋃₀ ℱ) ≤ 2)).trans rfl.le
  have h74 : ((7 : ℕ) : Cardinal.{u}) ≤ ((4 : ℕ) : Cardinal.{u}) :=
    h7.trans (hle_pow.trans (Nat.cast_le.mpr hpow))
  rw [Nat.cast_le] at h74; lia

/-- If `ℱ` is separating and union-closed and has an optimal yet non-abundant element, then
`(3 : WithBot ℕ∞) ≤ Order.krullDim ℱ`. -/
theorem three_le_krullDim_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) {x : α} (hopt : IsOptimal ℱ x)
    (hnot : ¬ IsAbundant ℱ x) : (3 : WithBot ℕ∞) ≤ Order.krullDim ℱ := by
  by_contra hlt; rw [not_le] at hlt
  refine hnot (isAbundant_of_isOptimal_of_krullDim_le_two hsep hℱ ?_ hopt)
  cases hdim : Order.krullDim ℱ with
  | bot => exact bot_le
  | coe a =>
      rw [hdim] at hlt
      cases a with
      | top => exact absurd hlt (by decide)
      | coe n =>
          have hn : n < 3 := by
            change ((n : ℕ∞) : WithBot ℕ∞) < ((3 : ℕ∞) : WithBot ℕ∞) at hlt; exact_mod_cast hlt
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by lia : n ≤ 2))

/-- Finite-family `Set.ncard` corollary: `3 ≤ (containingSubfamily ℱ x).ncard`. -/
theorem three_le_ncard_containingSubfamily_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) (hfin : ℱ.Finite)
    {x : α} (hopt : IsOptimal ℱ x) (hnot : ¬ IsAbundant ℱ x) :
    3 ≤ (containingSubfamily ℱ x).ncard := by
  simpa [← Set.cast_ncard (hfin.subset containingSubfamily_subset)] using
    three_le_cardinal_containingSubfamily_of_isOptimal_not_isAbundant hsep hℱ hopt hnot

/-- Finite-family `Set.ncard` corollary: `4 ≤ (avoidingSubfamily ℱ x).ncard`. -/
theorem four_le_ncard_avoidingSubfamily_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) (hfin : ℱ.Finite)
    {x : α} (hopt : IsOptimal ℱ x) (hnot : ¬ IsAbundant ℱ x) :
    4 ≤ (avoidingSubfamily ℱ x).ncard := by
  simpa [← Set.cast_ncard (hfin.subset avoidingSubfamily_subset)] using
    four_le_cardinal_avoidingSubfamily_of_isOptimal_not_isAbundant hsep hℱ hopt hnot

/-- Finite-family `Set.ncard` corollary: `7 ≤ ℱ.ncard`. -/
theorem seven_le_ncard_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) (hfin : ℱ.Finite)
    {x : α} (hopt : IsOptimal ℱ x) (hnot : ¬ IsAbundant ℱ x) : 7 ≤ ℱ.ncard := by
  simpa [← Set.cast_ncard hfin] using
    seven_le_cardinal_of_isOptimal_not_isAbundant hsep hℱ hopt hnot

/-- Finite-family `Set.ncard` corollary: `3 ≤ (⋃₀ ℱ).ncard`. -/
theorem three_le_ncard_sUnion_of_isOptimal_not_isAbundant
    (hsep : IsSeparatingFamily ℱ) (hℱ : IsUnionClosed ℱ) (hfin : ℱ.Finite)
    {x : α} (hopt : IsOptimal ℱ x) (hnot : ¬ IsAbundant ℱ x) : 3 ≤ (⋃₀ ℱ).ncard := by
  have hcs_sub : containingSubfamilies ℱ ⊆ ℱ.powerset := fun _ hS ↦ by
    obtain ⟨_, -, rfl⟩ := mem_containingSubfamilies.mp hS; exact containingSubfamily_subset
  have hcs_fin : (containingSubfamily ℱ '' (⋃₀ ℱ)).Finite := by
    rw [← containingSubfamilies_def]; exact hfin.powerset.subset hcs_sub
  have hU_fin : (⋃₀ ℱ).Finite := hcs_fin.of_finite_image (isSeparatingFamily_def.mp hsep)
  simpa [← Set.cast_ncard hU_fin] using
    three_le_cardinal_sUnion_of_isOptimal_not_isAbundant hsep hℱ hopt hnot

end MinimalityBounds

section KeyExample

/-- The `16`-set cyclic union-closed family on `Fin 5` (`0, 1, 2, 3, 4 ↔ 1, 2, 3, 4, 5`) of Krull
dimension `3`, consisting of all `5` cyclic pairs `{i, i + 1}`, all `5` cyclic triples
`{i, i + 1, i + 2}`, and all `6` subsets of cardinality at least `4`. -/
def keyExampleFamily : Set (Set (Fin 5)) :=
  {A : Set (Fin 5) |
    (∃ i : Fin 5, A = {i, i + 1}) ∨ (∃ i : Fin 5, A = {i, i + 1, i + 2}) ∨ 4 ≤ A.ncard}

theorem keyExampleFamily_def : keyExampleFamily = {A : Set (Fin 5) |
    (∃ i : Fin 5, A = {i, i + 1}) ∨ (∃ i : Fin 5, A = {i, i + 1, i + 2}) ∨ 4 ≤ A.ncard} := by
  rfl

@[simp, grind =]
theorem mem_keyExampleFamily {A : Set (Fin 5)} : A ∈ keyExampleFamily ↔
    (∃ i : Fin 5, A = {i, i + 1}) ∨ (∃ i : Fin 5, A = {i, i + 1, i + 2}) ∨ 4 ≤ A.ncard := by
  rfl

private lemma pairMem (i : Fin 5) : ({i, i + 1} : Set (Fin 5)) ∈ keyExampleFamily :=
  Or.inl ⟨i, rfl⟩

private lemma tripleMem (i : Fin 5) : ({i, i + 1, i + 2} : Set (Fin 5)) ∈ keyExampleFamily :=
  Or.inr (Or.inl ⟨i, rfl⟩)

private lemma mem_keyExampleFamily_of_four_le_ncard {A : Set (Fin 5)} (h : 4 ≤ A.ncard) :
    A ∈ keyExampleFamily := Or.inr (Or.inr h)

private def keyExampleFinsets : Finset (Finset (Fin 5)) :=
  {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4},
   {0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {0, 3, 4}, {0, 1, 4},
   {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
   {0, 1, 2, 3, 4}}

private lemma keyExampleFamily_eq_image_finsets :
    keyExampleFamily = (fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) '' keyExampleFinsets := by
  ext A; constructor
  · intro hA; classical
    rcases mem_keyExampleFamily.mp hA with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h4
    · clear hA; refine ⟨{i, i + 1}, ?_, by simp⟩; revert i; decide
    · clear hA; refine ⟨{i, i + 1, i + 2}, ?_, by simp⟩; revert i; decide
    · have hs : (Finset.univ.filter (· ∈ A) : Set (Fin 5)) = A := by ext; simp
      have h4s : 4 ≤ (Finset.univ.filter (· ∈ A)).card := by rwa [← Set.ncard_coe_finset, hs]
      have hdec : ∀ s : Finset (Fin 5), 4 ≤ s.card → s ∈ keyExampleFinsets := by decide
      exact ⟨Finset.univ.filter (· ∈ A), hdec _ h4s, hs⟩
  · rintro ⟨s, hs, rfl⟩
    rcases (by decide : ∀ t ∈ keyExampleFinsets, (∃ i : Fin 5, t = {i, i + 1}) ∨
        (∃ i : Fin 5, t = {i, i + 1, i + 2}) ∨ 4 ≤ t.card) s hs with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | h4
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr (Or.inl ⟨i, by simp⟩)
    · exact mem_keyExampleFamily_of_four_le_ncard (by rwa [Set.ncard_coe_finset])

private lemma mem_keyExampleFamily_of_finset {s : Finset (Fin 5)}
    (hs : s ∈ keyExampleFinsets) : (s : Set (Fin 5)) ∈ keyExampleFamily :=
  keyExampleFamily_eq_image_finsets ▸ mem_image_of_mem _ hs

theorem mem_keyExampleFamily_01 : ({0, 1} : Set (Fin 5)) ∈ keyExampleFamily := pairMem 0
theorem mem_keyExampleFamily_12 : ({1, 2} : Set (Fin 5)) ∈ keyExampleFamily := pairMem 1
theorem mem_keyExampleFamily_23 : ({2, 3} : Set (Fin 5)) ∈ keyExampleFamily := pairMem 2
theorem mem_keyExampleFamily_34 : ({3, 4} : Set (Fin 5)) ∈ keyExampleFamily := pairMem 3
theorem mem_keyExampleFamily_04 : ({0, 4} : Set (Fin 5)) ∈ keyExampleFamily := by
  rw [Set.pair_comm]; exact pairMem 4
theorem mem_keyExampleFamily_012 : ({0, 1, 2} : Set (Fin 5)) ∈ keyExampleFamily := tripleMem 0
theorem mem_keyExampleFamily_123 : ({1, 2, 3} : Set (Fin 5)) ∈ keyExampleFamily := tripleMem 1
theorem mem_keyExampleFamily_234 : ({2, 3, 4} : Set (Fin 5)) ∈ keyExampleFamily := tripleMem 2
theorem mem_keyExampleFamily_034 : ({0, 3, 4} : Set (Fin 5)) ∈ keyExampleFamily :=
  Or.inr (Or.inl ⟨3, by simp only [Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide⟩)
theorem mem_keyExampleFamily_014 : ({0, 1, 4} : Set (Fin 5)) ∈ keyExampleFamily :=
  Or.inr (Or.inl ⟨4, by simp only [Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide⟩)
theorem mem_keyExampleFamily_0123 : ({0, 1, 2, 3} : Set (Fin 5)) ∈ keyExampleFamily := by simp
theorem mem_keyExampleFamily_0124 : ({0, 1, 2, 4} : Set (Fin 5)) ∈ keyExampleFamily := by simp
theorem mem_keyExampleFamily_0134 : ({0, 1, 3, 4} : Set (Fin 5)) ∈ keyExampleFamily := by simp
theorem mem_keyExampleFamily_0234 : ({0, 2, 3, 4} : Set (Fin 5)) ∈ keyExampleFamily := by simp
theorem mem_keyExampleFamily_1234 : ({1, 2, 3, 4} : Set (Fin 5)) ∈ keyExampleFamily := by simp
theorem mem_keyExampleFamily_01234 : ({0, 1, 2, 3, 4} : Set (Fin 5)) ∈ keyExampleFamily := by simp

private lemma univ_mem_keyExampleFamily : (Set.univ : Set (Fin 5)) ∈ keyExampleFamily :=
  mem_keyExampleFamily_of_four_le_ncard (by simp)

@[simp]
theorem sUnion_keyExampleFamily : ⋃₀ keyExampleFamily = Set.univ := by
  ext z; exact ⟨fun _ ↦ mem_univ z,
    fun _ ↦ mem_sUnion.mpr ⟨Set.univ, univ_mem_keyExampleFamily, mem_univ z⟩⟩

/-- The family `keyExampleFamily` has cardinality `16`. -/
theorem ncard_keyExampleFamily : keyExampleFamily.ncard = 16 := by
  rw [keyExampleFamily_eq_image_finsets,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]; decide

/-- The family `keyExampleFamily` is nontrivial. -/
theorem isNontrivialFamily_keyExampleFamily : IsNontrivialFamily keyExampleFamily := by
  rw [isNontrivialFamily_iff, sUnion_keyExampleFamily]; exact ⟨0, mem_univ 0⟩

private def shiftSet (k : Fin 5) (A : Set (Fin 5)) : Set (Fin 5) := (· + k) '' A

private lemma mem_shiftSet {k y : Fin 5} {A : Set (Fin 5)} : y ∈ shiftSet k A ↔ y - k ∈ A :=
  ⟨fun ⟨_, ha, h⟩ ↦ h ▸ by simpa using ha, fun hy ↦ ⟨y - k, hy, sub_add_cancel y k⟩⟩

private lemma shiftSet_neg_cancel (k : Fin 5) (A : Set (Fin 5)) :
    shiftSet (-k) (shiftSet k A) = A := by ext y; simp [mem_shiftSet]

private lemma shiftSet_neg_cancel_right (k : Fin 5) (A : Set (Fin 5)) :
    shiftSet k (shiftSet (-k) A) = A := by ext y; simp [mem_shiftSet]

private lemma shiftSet_union (k : Fin 5) (A B : Set (Fin 5)) :
    shiftSet k (A ∪ B) = shiftSet k A ∪ shiftSet k B := Set.image_union _ _ _

private lemma shiftSet_ncard (k : Fin 5) (A : Set (Fin 5)) : (shiftSet k A).ncard = A.ncard :=
  Set.ncard_image_of_injective A (add_left_injective k)

private lemma shiftSet_pair (k i : Fin 5) :
    shiftSet k ({i, i + 1} : Set (Fin 5)) = {i + k, i + k + 1} := by
  ext y; simp [mem_shiftSet, sub_eq_iff_eq_add, add_right_comm]

private lemma shiftSet_triple (k i : Fin 5) :
    shiftSet k ({i, i + 1, i + 2} : Set (Fin 5)) = {i + k, i + k + 1, i + k + 2} := by
  ext y; simp [mem_shiftSet, sub_eq_iff_eq_add, add_right_comm]

private lemma shiftSet_mem_keyExampleFamily_iff {k : Fin 5} {A : Set (Fin 5)} :
    shiftSet k A ∈ keyExampleFamily ↔ A ∈ keyExampleFamily := by
  suffices ∀ (m : Fin 5) (S : Set (Fin 5)), S ∈ keyExampleFamily →
      shiftSet m S ∈ keyExampleFamily from
    ⟨fun h ↦ shiftSet_neg_cancel k A ▸ this (-k) (shiftSet k A) h, this k A⟩
  intro m S hS
  rcases mem_keyExampleFamily.mp hS with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h4
  · rw [shiftSet_pair]; exact pairMem _
  · rw [shiftSet_triple]; exact tripleMem _
  · exact mem_keyExampleFamily_of_four_le_ncard (by rwa [shiftSet_ncard])

/-- The family `keyExampleFamily` is union-closed. -/
theorem isUnionClosed_keyExampleFamily : IsUnionClosed keyExampleFamily := by
  rw [isUnionClosed_def]
  have hp : ∀ j : Fin 5,
      ({0, 0 + 1} : Finset (Fin 5)) ∪ {j, j + 1} ∈ keyExampleFinsets := by decide
  have ht : ∀ j : Fin 5,
      ({0, 0 + 1} : Finset (Fin 5)) ∪ {j, j + 1, j + 2} ∈ keyExampleFinsets := by decide
  have htt : ∀ j : Fin 5,
      ({0, 0 + 1, 0 + 2} : Finset (Fin 5)) ∪ {j, j + 1, j + 2} ∈ keyExampleFinsets := by decide
  intro A hA B hB
  rcases mem_keyExampleFamily.mp hA with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h4
  · rcases mem_keyExampleFamily.mp hB with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hB4
    · rw [← shiftSet_mem_keyExampleFamily_iff (k := -i), shiftSet_union, shiftSet_pair,
        shiftSet_pair]
      simpa only [add_neg_cancel, ← Finset.coe_singleton, ← Finset.coe_insert,
        ← Finset.coe_union] using mem_keyExampleFamily_of_finset (hp (j + -i))
    · rw [← shiftSet_mem_keyExampleFamily_iff (k := -i), shiftSet_union, shiftSet_pair,
        shiftSet_triple]
      simpa only [add_neg_cancel, ← Finset.coe_singleton, ← Finset.coe_insert,
        ← Finset.coe_union] using mem_keyExampleFamily_of_finset (ht (j + -i))
    · exact mem_keyExampleFamily_of_four_le_ncard
        (hB4.trans (Set.ncard_le_ncard subset_union_right (Set.toFinite _)))
  · rcases mem_keyExampleFamily.mp hB with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hB4
    · rw [union_comm, ← shiftSet_mem_keyExampleFamily_iff (k := -j), shiftSet_union,
        shiftSet_pair, shiftSet_triple]
      simpa only [add_neg_cancel, ← Finset.coe_singleton, ← Finset.coe_insert,
        ← Finset.coe_union] using mem_keyExampleFamily_of_finset (ht (i + -j))
    · rw [← shiftSet_mem_keyExampleFamily_iff (k := -i), shiftSet_union, shiftSet_triple,
        shiftSet_triple]
      simpa only [add_neg_cancel, ← Finset.coe_singleton, ← Finset.coe_insert,
        ← Finset.coe_union] using mem_keyExampleFamily_of_finset (htt (j + -i))
    · exact mem_keyExampleFamily_of_four_le_ncard
        (hB4.trans (Set.ncard_le_ncard subset_union_right (Set.toFinite _)))
  · exact mem_keyExampleFamily_of_four_le_ncard
      (h4.trans (Set.ncard_le_ncard subset_union_left (Set.toFinite _)))

private lemma eq_of_containingSubfamily_subset_keyExampleFamily {x y : Fin 5}
    (hsub : containingSubfamily keyExampleFamily x ⊆ containingSubfamily keyExampleFamily y) :
    y = x := by
  have hx41 : x + 4 + 1 = x := by
    rw [add_assoc, show (4 + 1 : Fin 5) = 0 by decide, add_zero]
  have h1 := mem_containingSubfamily.mp
    (hsub (mem_containingSubfamily.mpr ⟨pairMem x, mem_insert x _⟩))
  have h2_x : x ∈ ({x + 4, x + 4 + 1} : Set (Fin 5)) := by
    rw [hx41]; exact mem_insert_of_mem _ (mem_singleton x)
  have h2 := mem_containingSubfamily.mp
    (hsub (mem_containingSubfamily.mpr ⟨pairMem (x + 4), h2_x⟩))
  rcases h1.2 with h1a | h1b
  · exact h1a
  · rcases h2.2 with h2a | h2b
    · exfalso; have h14 : (1 : Fin 5) = 4 := add_left_cancel (h1b.symm.trans h2a)
      revert h14; decide
    · rwa [mem_singleton_iff, hx41] at h2b

/-- The family `keyExampleFamily` is separating. -/
theorem isSeparatingFamily_keyExampleFamily : IsSeparatingFamily keyExampleFamily := by
  rw [isSeparatingFamily_iff]
  exact fun _ _ _ _ hxy ↦ (eq_of_containingSubfamily_subset_keyExampleFamily hxy.subset).symm

private lemma ncard_mem_keyExampleFamily {A : Set (Fin 5)} (hA : A ∈ keyExampleFamily) :
    2 ≤ A.ncard ∧ A.ncard ≤ 5 := by
  refine ⟨?_, by
    simpa using Set.ncard_le_ncard (subset_univ A) (Set.toFinite (Set.univ : Set (Fin 5)))⟩
  have hne : ∀ i : Fin 5, i ≠ i + 1 := fun i h ↦ by
    have : (0 : Fin 5) = 1 := by simpa using congrArg (· - i) h
    revert this; decide
  rcases mem_keyExampleFamily.mp hA with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h4
  · rw [ncard_pair (hne i)]
  · exact (ncard_pair (hne i)) ▸ Set.ncard_le_ncard
      (by rintro _ (rfl | rfl) <;> simp) (Set.toFinite _)
  · lia

/-- The family `keyExampleFamily` has Krull dimension `3`. -/
theorem krullDim_keyExampleFamily : Order.krullDim keyExampleFamily = 3 := by
  refine le_antisymm (krullDim_le_of_ncard_bounds (fun _ hA ↦ (ncard_mem_keyExampleFamily hA).1)
    fun _ hA ↦ (ncard_mem_keyExampleFamily hA).2) ?_
  refine Order.le_krullDim_iff.mpr
    ⟨⟨3, ![⟨{0, 1}, mem_keyExampleFamily_01⟩, ⟨{0, 1, 2}, mem_keyExampleFamily_012⟩,
          ⟨{0, 1, 2, 3}, mem_keyExampleFamily_0123⟩, ⟨Set.univ, univ_mem_keyExampleFamily⟩],
      fin3_cases
        (subtype_lt_of_ssubset (by rintro _ (rfl | rfl) <;> simp)
          (by simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide))
        (subtype_lt_of_ssubset (by rintro _ (rfl | rfl | rfl) <;> simp)
          (by simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff]; decide))
        (subtype_lt_of_ssubset (subset_univ _) (by
          simp only [ne_eq, Set.ext_iff, mem_insert_iff, mem_singleton_iff, mem_univ]; decide))⟩,
      rfl⟩

/-- Every element `x : Fin 5` is optimal in `keyExampleFamily`. -/
theorem isOptimal_keyExampleFamily (x : Fin 5) : IsOptimal keyExampleFamily x := by
  refine isOptimal_iff.mpr ⟨sUnion_keyExampleFamily ▸ mem_univ x, fun y _ hsub ↦ ?_⟩
  rw [eq_of_containingSubfamily_subset_keyExampleFamily hsub]

private lemma shiftSet_injective (x : Fin 5) : Function.Injective (shiftSet x) := fun A B h ↦ by
  rw [← shiftSet_neg_cancel x A, ← shiftSet_neg_cancel x B, h]

private lemma shiftSet_image_containingSubfamily (x : Fin 5) :
    shiftSet x '' containingSubfamily keyExampleFamily 0 =
      containingSubfamily keyExampleFamily x := by
  ext B; refine ⟨?_, fun hB ↦ ?_⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hAmem, h0A⟩ := mem_containingSubfamily.mp hA
    exact mem_containingSubfamily.mpr ⟨shiftSet_mem_keyExampleFamily_iff.mpr hAmem,
      by simpa [mem_shiftSet] using h0A⟩
  · obtain ⟨hBmem, hxB⟩ := mem_containingSubfamily.mp hB
    exact ⟨shiftSet (-x) B, mem_containingSubfamily.mpr
      ⟨shiftSet_mem_keyExampleFamily_iff.mpr hBmem, by simpa [mem_shiftSet] using hxB⟩,
      shiftSet_neg_cancel_right x B⟩

/-- Every element `x : Fin 5` belongs to `10` of the `16` sets in `keyExampleFamily`. -/
theorem ncard_containingSubfamily_keyExampleFamily (x : Fin 5) :
    (containingSubfamily keyExampleFamily x).ncard = 10 := by
  rw [← shiftSet_image_containingSubfamily x,
    Set.ncard_image_of_injective _ (shiftSet_injective x)]
  have h0 : containingSubfamily keyExampleFamily 0 =
      (fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) '' (keyExampleFinsets.filter (0 ∈ ·)) := by
    ext A; rw [mem_containingSubfamily, keyExampleFamily_eq_image_finsets]
    simp only [mem_image, Finset.mem_coe, Finset.mem_filter]
    exact ⟨by rintro ⟨⟨s, hs, rfl⟩, h0s⟩; exact ⟨s, ⟨hs, h0s⟩, rfl⟩,
      by rintro ⟨s, ⟨hs, h0s⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, h0s⟩⟩
  rw [h0, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]; decide

/-- Every element `x : Fin 5` is abundant in `keyExampleFamily`. -/
theorem isAbundant_keyExampleFamily (x : Fin 5) : IsAbundant keyExampleFamily x := by
  rw [isAbundant_iff_ncard_of_finite (Set.toFinite _), sUnion_keyExampleFamily,
    ncard_keyExampleFamily, ncard_containingSubfamily_keyExampleFamily x]
  exact ⟨mem_univ x, by decide⟩

/-- In `keyExampleFamily`, `{2, 3}` (representing `{3, 4}` in `{1, 2, 3, 4, 5}`) avoids `0` and has
no `0`-cover in `keyExampleFamily`. -/
theorem not_isElemCover_keyExampleFamily_zero :
    ({2, 3} : Set (Fin 5)) ∈ avoidingSubfamily keyExampleFamily 0 ∧
      ∀ B, ¬ IsElemCover keyExampleFamily 0 {2, 3} B := by
  refine ⟨mem_avoidingSubfamily.mpr ⟨mem_keyExampleFamily_23, by simp⟩, fun B hcov ↦ ?_⟩
  obtain ⟨-, hB_cont, hsub, hmid⟩ := isElemCover_iff.mp hcov
  obtain ⟨hB_mem, h0B⟩ := mem_containingSubfamily.mp hB_cont
  have h2B : (2 : Fin 5) ∈ B := hsub.subset (by simp)
  have h3B : (3 : Fin 5) ∈ B := hsub.subset (by simp)
  by_cases h1B : (1 : Fin 5) ∈ B
  · rcases hmid mem_keyExampleFamily_123 (by rintro _ (rfl | rfl) <;> simp)
        (by rintro _ (rfl | rfl | rfl) <;> assumption) with heq | heq
    · exact absurd (heq ▸ by simp : (1 : Fin 5) ∈ ({2, 3} : Set (Fin 5))) (by simp)
    · rw [← heq] at h0B; simp at h0B
  · have h4B : (4 : Fin 5) ∈ B := by
      by_contra h4B
      have hBeq : B = {0, 2, 3} := by
        ext z; revert z
        refine fin5_cases (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
      rw [hBeq, keyExampleFamily_eq_image_finsets] at hB_mem
      rcases hB_mem with ⟨s, hs, hs_eq⟩
      have hs_eq' : s = {0, 2, 3} := Finset.coe_inj.mp (by simpa using hs_eq)
      exact absurd (hs_eq' ▸ hs) (by decide)
    rcases hmid mem_keyExampleFamily_234 (by rintro _ (rfl | rfl) <;> simp)
        (by rintro _ (rfl | rfl | rfl) <;> assumption) with heq | heq
    · exact absurd (heq ▸ by simp : (4 : Fin 5) ∈ ({2, 3} : Set (Fin 5))) (by simp)
    · rw [← heq] at h0B; simp at h0B

private lemma isElemCover_shiftSet {k m : Fin 5} {A B : Set (Fin 5)}
    (h : IsElemCover keyExampleFamily m A B) :
    IsElemCover keyExampleFamily (m + k) (shiftSet k A) (shiftSet k B) := by
  obtain ⟨hAmem, hBcont, hAB, hmid⟩ := isElemCover_iff.mp h
  obtain ⟨hBmem, hmB⟩ := mem_containingSubfamily.mp hBcont
  refine isElemCover_iff.mpr ⟨shiftSet_mem_keyExampleFamily_iff.mpr hAmem,
    mem_containingSubfamily.mpr ⟨shiftSet_mem_keyExampleFamily_iff.mpr hBmem,
      by simpa [mem_shiftSet] using hmB⟩,
    ssubset_iff_subset_ne.mpr ⟨Set.image_mono hAB.subset,
      mt (fun heq ↦ (shiftSet_injective k) heq) hAB.ne⟩,
    fun C hC hAC hCB ↦ ?_⟩
  rcases hmid (shiftSet_mem_keyExampleFamily_iff.mpr hC)
      (by rw [← shiftSet_neg_cancel k A]; exact Set.image_mono hAC)
      (by rw [← shiftSet_neg_cancel k B]; exact Set.image_mono hCB) with heq | heq
  · exact Or.inl (by rw [← shiftSet_neg_cancel_right k C, heq])
  · exact Or.inr (by rw [← shiftSet_neg_cancel_right k C, heq])

/-- For every `x : Fin 5`, there exists `A ∈ avoidingSubfamily keyExampleFamily x` (namely
`{x + 2, x + 3}`) that admits no `x`-cover in `keyExampleFamily`. -/
theorem forall_exists_avoidingSubfamily_no_elemCover_keyExampleFamily (x : Fin 5) :
    ∃ A ∈ avoidingSubfamily keyExampleFamily x, ∀ B, ¬ IsElemCover keyExampleFamily x A B := by
  have hshift : ({x + 2, x + 3} : Set (Fin 5)) = shiftSet x {2, 3} := by
    ext z; simp [mem_shiftSet, sub_eq_iff_eq_add, add_comm]
  have h0av := mem_avoidingSubfamily.mp not_isElemCover_keyExampleFamily_zero.1
  refine ⟨({x + 2, x + 3} : Set (Fin 5)), ?_, fun B hcov ↦ ?_⟩
  · rw [hshift, mem_avoidingSubfamily, shiftSet_mem_keyExampleFamily_iff]
    exact ⟨h0av.1, by simp [mem_shiftSet, h0av.2]⟩
  · have hcov0 := isElemCover_shiftSet (k := -x) (hshift ▸ hcov)
    rw [add_neg_cancel, shiftSet_neg_cancel] at hcov0
    exact not_isElemCover_keyExampleFamily_zero.2 (shiftSet (-x) B) hcov0

end KeyExample

end Papers.arxiv_2412_18740

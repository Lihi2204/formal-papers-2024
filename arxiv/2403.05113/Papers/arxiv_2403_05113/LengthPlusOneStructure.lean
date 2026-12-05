module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, Andrew Li,
   Tiffany Zhu, "On the set partitions that require maximum sorts through the $aba-$avoiding
   stack", arXiv:2403.05113, https://arxiv.org/abs/2403.05113. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2403_05113.MainTheorem1

/-!
# Structural Theory for $|p| = 2N(p) + 1$ Partitions (Lemmas 3.2 and 3.3)

This module establishes the quotient-cardinality transport to canonical restricted growth words,
first-appearance and truncation utilities, **Lemma 3.2** (`lemma_3_2`),
**Lemma 3.3** (`lemma_3_3`), and the shared block-decomposition lemmas used
in Lemmas 3.4 and 3.5 (`proofs.tex`, lines 16–33):

* **Lemma 3.2** (`lemma_3_2`): if $|p| = 2N(p) + 1$ and $\phi_{aba}^{N(p)-1}(p)$
  is unsorted, there exists a unique $a_* \in p$ with $|\mathrm{ind}_p(a_*)| = 3$, and every other
  $a \in p$ satisfies $|\mathrm{ind}_p(a)| = 2$.
* **Lemma 3.3** (`lemma_3_3`): if in addition $|\mathrm{ind}_p(p_1)| = 2$,
  then $\mathrm{mcount}(p_{[1:\mathrm{ind}_p^2(p_1)]}) \le 2$ and
  $\mathrm{mcount}(p_{[\mathrm{ind}_p^2(p_1):|p|]}) \le 2$.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section EquivarianceAndQuotientCard

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- `indSingleton` is preserved under any injective alphabet relabeling. -/
theorem indSingleton_map_injective {f : A → B} (hf : Function.Injective f)
    (p : List A) (a : A) :
    indSingleton (p.map f) (f a) = indSingleton p a := by
  ext k
  rw [mem_indSingleton_iff, mem_indSingleton_iff]
  simp only [List.length_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, hget⟩
    refine ⟨h1, h2, hf ?_⟩
    simpa using hget
  · rintro ⟨h1, h2, hget⟩
    refine ⟨h1, h2, ?_⟩
    simpa using congrArg f hget

/-- `indSingletonNth` is preserved under any injective alphabet relabeling. -/
theorem indSingletonNth_map_injective {f : A → B} (hf : Function.Injective f)
    (p : List A) (a : A) (i : ℕ) :
    indSingletonNth (p.map f) (f a) i = indSingletonNth p a i := by
  simp [indSingletonNth_def, indSingleton_map_injective hf]

omit [DecidableEq A] in
/-- Lifts a `WordEquiv`-invariant predicate on `List A` to equivalence classes in
`Quotient (wordEquivSetoid A)`. -/
def OnWordClass (P : List A → Prop) (hP : ∀ {p q : List A}, WordEquiv p q → (P p ↔ P q)) :
    Quotient (wordEquivSetoid A) → Prop :=
  Quotient.lift P fun _ _ h ↦ propext (hP h)

omit [DecidableEq A] in
@[simp]
theorem onWordClass_mk (P : List A → Prop)
    (hP : ∀ {p q : List A}, WordEquiv p q → (P p ↔ P q)) (p : List A) :
    OnWordClass P hP (Quotient.mk (wordEquivSetoid A) p) ↔ P p :=
  Iff.rfl

omit [DecidableEq A] in
/-- Transport theorem counting equivalence classes in `Quotient (wordEquivSetoid A)` via a finite
set `s : Finset (List ℕ)` of canonical restricted growth words. -/
theorem natCard_quotient_eq_finset_rgw [Infinite A]
    (P_A : List A → Prop) (hP : ∀ {p q : List A}, WordEquiv p q → (P_A p ↔ P_A q))
    (P_N : List ℕ → Prop)
    (hEmb : ∀ r : List ℕ, P_A (r.map (Infinite.natEmbedding A)) ↔ P_N r)
    (s : Finset (List ℕ)) (hs : ∀ r : List ℕ, r ∈ s ↔ IsRGW r ∧ P_N r) :
    Nat.card { q : Quotient (wordEquivSetoid A) // OnWordClass P_A hP q } = s.card := by
  classical
  have heqv₁ :
      { q : Quotient (wordEquivSetoid A) // OnWordClass P_A hP q } ≃
        { r : { r : List ℕ // IsRGW r } // P_N r.1 } := by
    refine
      { toFun := fun ⟨q, hq⟩ ↦ ⟨quotientWordEquivRGW A q, ?_⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨(quotientWordEquivRGW A).symm r, ?_⟩
        left_inv := fun ⟨q, _⟩ ↦ Subtype.ext ((quotientWordEquivRGW A).left_inv q)
        right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((quotientWordEquivRGW A).right_inv r) }
    · have hq' : OnWordClass P_A hP
          ((quotientWordEquivRGW A).symm (quotientWordEquivRGW A q)) := by
        rwa [Equiv.symm_apply_apply]
      exact (hEmb (quotientWordEquivRGW A q).1).mp hq'
    · exact (hEmb r.1).mpr hr
  have heqv₂ :
      { r : { r : List ℕ // IsRGW r } // P_N r.1 } ≃ { r : List ℕ // r ∈ s } :=
    { toFun := fun ⟨⟨r, hrgw⟩, hp⟩ ↦ ⟨r, (hs r).mpr ⟨hrgw, hp⟩⟩
      invFun := fun ⟨r, hrs⟩ ↦ ⟨⟨r, ((hs r).mp hrs).1⟩, ((hs r).mp hrs).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr (heqv₁.trans heqv₂)]
  simp

end EquivarianceAndQuotientCard

section FirstAppearancesAndRGWHelpers

variable {A : Type*} [DecidableEq A]

/-- Filtering commutes with `firstAppearances`. -/
theorem filter_firstAppearances (w : List A) (q : A → Bool) :
    (firstAppearances w).filter q = firstAppearances (w.filter q) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hqx : q x = true
    · simp only [firstAppearances_cons, List.filter_cons_of_pos hqx]
      congr 1
      rw [List.filter_comm, ih]
    · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
      simp only [firstAppearances_cons, hqf, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg]
      rw [List.filter_comm, ih, List.filter_eq_self]
      intro y hy
      have hy_mem : y ∈ xs.filter q := mem_firstAppearances.mp hy
      have hqy : q y = true := (List.mem_filter.mp hy_mem).2
      exact decide_eq_true fun h : y = x ↦ hqx (h ▸ hqy)

/-- If `u` is duplicate-free, `firstAppearances u = u`. -/
theorem firstAppearances_of_nodup {u : List A} (hu : u.Nodup) : firstAppearances u = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hu
    simp only [firstAppearances_cons, ih hu.2]
    congr 1
    rw [List.filter_eq_self]
    intro y hy
    exact decide_eq_true fun h : y = x ↦ hu.1 (h ▸ hy)

/-- Appending a suffix whose alphabets already appear in `u` leaves `firstAppearances` unchanged. -/
theorem firstAppearances_append_of_subset {u v : List A} (h : ∀ x ∈ v, x ∈ u) :
    firstAppearances (u ++ v) = firstAppearances u := by
  induction hlen : u.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons y ys => exact False.elim (List.not_mem_nil (h y List.mem_cons_self))
    | cons x xs =>
      simp only [List.cons_append, firstAppearances_cons]
      congr 1
      rw [filter_firstAppearances, List.filter_append, filter_firstAppearances]
      have hlt : (xs.filter (· ≠ x)).length < n := by
        have hle := List.length_filter_le (· ≠ x) xs
        simp only [List.length_cons] at hlen
        omega
      have hsub : ∀ y ∈ v.filter (· ≠ x), y ∈ xs.filter (· ≠ x) := by
        intro y hy
        obtain ⟨hyv, hne⟩ := List.mem_filter.mp hy
        rcases List.mem_cons.mp (h y hyv) with rfl | hyxs
        · exact absurd rfl (of_decide_eq_true hne)
        · exact List.mem_filter.mpr ⟨hyxs, hne⟩
      exact ih _ hlt hsub rfl

/-- Appending a disjoint suffix concatenates `firstAppearances`. -/
theorem firstAppearances_append_disjoint {u v : List A} (hdisj : ∀ x ∈ u, x ∉ v) :
    firstAppearances (u ++ v) = firstAppearances u ++ firstAppearances v := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx_v : x ∉ v := hdisj x List.mem_cons_self
    have hdisj' : ∀ y ∈ xs, y ∉ v := fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, firstAppearances_cons, ih hdisj', List.filter_append]
    have hfv : (firstAppearances v).filter (· ≠ x) = firstAppearances v := by
      rw [List.filter_eq_self]
      intro y hy
      exact decide_eq_true fun h : y = x ↦ hx_v (h ▸ mem_firstAppearances.mp hy)
    rw [hfv]

/-- For every canonical RGW `r`, `firstAppearances r = List.range (numAlphabets r)`. -/
theorem firstAppearances_of_isRGW {r : List ℕ} (hr : IsRGW r) :
    firstAppearances r = List.range (numAlphabets r) := by
  have hinj : Set.InjOn (fun a ↦ (firstAppearances r).idxOf a) { x | x ∈ r } := by
    intro x hx y hy hxy
    have hx' := List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr hx)
    have hy' := List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr hy)
    have h1 := List.getElem_idxOf hx'
    have h2 := List.getElem_idxOf hy'
    rw [← h1, ← h2]
    simp [hxy]
  have hmap : firstAppearances (toRGW r) =
      (firstAppearances r).map (fun a ↦ (firstAppearances r).idxOf a) :=
    firstAppearances_map_injOn hinj
  rw [hr] at hmap
  rw [hmap]
  have hnd := nodup_firstAppearances r
  have hlen := length_firstAppearances r
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.Nodup.idxOf_getElem hnd i (by simpa using hi1)

/-- Conversely, any word `r : List ℕ` with `firstAppearances r = List.range N` is an RGW with
`numAlphabets r = N`. -/
theorem isRGW_of_firstAppearances_eq_range {r : List ℕ} {N : ℕ}
    (hfa : firstAppearances r = List.range N) :
    IsRGW r ∧ numAlphabets r = N := by
  have hnum : numAlphabets r = N := by
    rw [← length_firstAppearances r, hfa, List.length_range]
  refine ⟨?_, hnum⟩
  rw [isRGW_iff, toRGW_def]
  rw [hfa]
  have hidx : ∀ a ∈ r, (List.range N).idxOf a = a := by
    intro a ha
    have ha_range : a ∈ List.range N := hfa ▸ mem_firstAppearances.mpr ha
    have hlt : a < (List.range N).length := by
      simp [List.mem_range.mp ha_range]
    simpa using List.Nodup.idxOf_getElem List.nodup_range a hlt
  calc
    (r.map fun a ↦ (List.range N).idxOf a) = r.map id :=
      List.map_congr_left fun a ha ↦ hidx a ha
    _ = r := List.map_id r

end FirstAppearancesAndRGWHelpers

section Lemma32AndLemma33

variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
private theorem existsUnique_of_sum_eq_one {s : Finset A} {f : A → ℕ}
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃! a, a ∈ s ∧ f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | @insert x t hxt ih =>
    rw [Finset.sum_insert hxt] at hsum
    by_cases hfx : f x = 0
    · rw [hfx, Nat.zero_add] at hsum
      obtain ⟨a, ⟨hat, hfa1, hrest⟩, huniq⟩ := ih hsum
      refine ⟨a, ⟨Finset.mem_insert_of_mem hat, hfa1, ?_⟩, ?_⟩
      · intro b hb hba
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact hfx
        · exact hrest b hbt hba
      · rintro y ⟨hy, hfy1, hyrest⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · omega
        · exact huniq y ⟨hyt, hfy1, fun b hbt hby ↦ hyrest b (Finset.mem_insert_of_mem hbt) hby⟩
    · have hfx1 : f x = 1 := by omega
      have hsum_t : ∑ z ∈ t, f z = 0 := by omega
      have ht0 : ∀ b ∈ t, f b = 0 := Finset.sum_eq_zero_iff.mp hsum_t
      refine ⟨x, ⟨Finset.mem_insert_self x t, hfx1, ?_⟩, ?_⟩
      · intro b hb hbx
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact absurd rfl hbx
        · exact ht0 b hbt
      · rintro y ⟨hy, hfy1, -⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · rfl
        · have hy0 := ht0 y hyt
          omega

/-- **Lemma 3.2** (`proofs.tex`, lines 18–20):
If `p` satisfies $|p| = 2N(p) + 1$ and is not sorted after applying $\phi_{aba}^{N(p)-1}$, then
there exists a unique $a_* \in p$ such that $|\mathrm{ind}_p(a_*)| = 3$, and for every other
$a \in p$, $|\mathrm{ind}_p(a)| = 2$. -/
theorem lemma_3_2 {p : List A}
    (hlen : p.length = 2 * numAlphabets p + 1)
    (hunsort : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p)) :
    ∃! aStar, aStar ∈ p ∧ (indSingleton p aStar).card = 3 ∧
      ∀ a ∈ p, a ≠ aStar → (indSingleton p a).card = 2 := by
  have hC0 : clumpedCount p = 0 := by
    simpa using corollary_2_3 hunsort (Nat.zero_le _)
  have hge2 : ∀ a ∈ p.toFinset, 2 ≤ p.count a := by
    intro a ha
    apply count_ge_two_of_not_isClumped
    intro hcl
    have hpos : 0 < clumpedCount p :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hcl⟩⟩
    omega
  have hsum_split :
      (∑ a ∈ p.toFinset, (p.count a - 2)) + 2 * numAlphabets p =
        ∑ a ∈ p.toFinset, p.count a := by
    have h2 : 2 * numAlphabets p = ∑ _a ∈ p.toFinset, 2 := by
      simp [numAlphabets_def, Nat.mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have h := hge2 a ha
    omega
  rw [sum_count_toFinset, hlen] at hsum_split
  have hsum1 : ∑ a ∈ p.toFinset, (p.count a - 2) = 1 := by omega
  obtain ⟨aStar, ⟨ha_mem, ha_diff, hrest⟩, huniq⟩ := existsUnique_of_sum_eq_one hsum1
  have ha_p : aStar ∈ p := List.mem_toFinset.mp ha_mem
  have ha_ge2 : 2 ≤ p.count aStar := hge2 aStar ha_mem
  refine ⟨aStar, ⟨ha_p, ?_, ?_⟩, ?_⟩
  · rw [card_indSingleton]
    omega
  · intro a hap hne
    have ha_fin : a ∈ p.toFinset := List.mem_toFinset.mpr hap
    have hd0 := hrest a ha_fin hne
    have hg2 := hge2 a ha_fin
    rw [card_indSingleton]
    omega
  · rintro y ⟨hyp, hy3, hyrest⟩
    apply huniq y
    rw [card_indSingleton] at hy3
    refine ⟨List.mem_toFinset.mpr hyp, by omega, fun b hb hby ↦ ?_⟩
    have hb2 := hyrest b (List.mem_toFinset.mp hb) hby
    rw [card_indSingleton] at hb2
    omega

/-- Companion formulation of **Lemma 3.2** separating unique existence of the multiplicity-`3`
alphabet from the multiplicity-`2` property of all other alphabets. -/
theorem lemma_3_2_existsUnique_three {p : List A}
    (hlen : p.length = 2 * numAlphabets p + 1)
    (hunsort : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p)) :
    (∃! aStar, aStar ∈ p ∧ (indSingleton p aStar).card = 3) ∧
      ∀ a ∈ p, (indSingleton p a).card ≠ 3 → (indSingleton p a).card = 2 := by
  obtain ⟨aStar, ⟨ha_p, ha3, hrest⟩, _⟩ := lemma_3_2 hlen hunsort
  refine ⟨⟨aStar, ⟨ha_p, ha3⟩, ?_⟩, ?_⟩
  · rintro y ⟨hyp, hy3⟩
    by_contra hne
    have hy2 := hrest y hyp hne
    omega
  · intro a hap hne3
    have hne : a ≠ aStar := fun h ↦ hne3 (h ▸ ha3)
    exact hrest a hap hne

/-- Any word unsorted after $N(p) - 1$ steps has $N(p) \ge 3$. -/
theorem three_le_numAlphabets_of_unsorted {p : List A}
    (hunsort : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p)) :
    3 ≤ numAlphabets p := by
  by_contra hlt
  exact hunsort (isSorted_phiAbaIter_sub_one_of_numAlphabets_le_two (by omega))

/-- Sorting a two-element `Finset ℕ` `{u, v}` with `u < v` produces `[u, v]`. -/
theorem sort_pair_of_lt {u v : ℕ} (huv : u < v) :
    ({u, v} : Finset ℕ).sort (· ≤ ·) = [u, v] := by
  have hlen : (({u, v} : Finset ℕ).sort (· ≤ ·)).length = 2 := by
    rw [Finset.length_sort, Finset.card_pair (Nat.ne_of_lt huv)]
  have hnd := Finset.sort_nodup ({u, v} : Finset ℕ) (· ≤ ·)
  have hpw := Finset.pairwise_sort ({u, v} : Finset ℕ) (· ≤ ·)
  rcases l_eq : ({u, v} : Finset ℕ).sort (· ≤ ·) with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp [l_eq] at hlen
  · simp [l_eq] at hlen
  · rw [l_eq] at hnd hpw
    have hxy_le : x ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hx_mem : x ∈ ({u, v} : Finset ℕ) := by
      rw [← Finset.mem_sort (· ≤ ·), l_eq]
      exact List.mem_cons_self
    have hy_mem : y ∈ ({u, v} : Finset ℕ) := by
      rw [← Finset.mem_sort (· ≤ ·), l_eq]
      exact List.mem_cons_of_mem x List.mem_cons_self
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
    have hne_xy : x ≠ y := by
      simp only [List.nodup_cons, List.mem_singleton] at hnd
      exact hnd.1
    rcases hx_mem with rfl | rfl
    · rcases hy_mem with rfl | rfl
      · exact absurd rfl hne_xy
      · rfl
    · rcases hy_mem with rfl | rfl
      · omega
      · exact absurd rfl hne_xy
  · simp [l_eq] at hlen

/-- In `p = [a] ++ s₁ ++ [a] ++ s₂` (`a ∉ s₁`, `a ∉ s₂`), `indSingleton p a = {1, |s₁| + 2}`. -/
theorem indSingleton_two_occ {a : A} {s₁ s₂ : List A} (hs₁ : a ∉ s₁) (hs₂ : a ∉ s₂) :
    indSingleton ([a] ++ s₁ ++ [a] ++ s₂) a = {1, s₁.length + 2} := by
  have hp_eq : [a] ++ s₁ ++ [a] ++ s₂ = a :: (s₁ ++ a :: s₂) := by
    simp [List.append_assoc]
  rw [hp_eq]
  ext k
  rw [mem_indSingleton_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.length_cons, List.length_append]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, hget⟩
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hm_lt : m < (s₁ ++ a :: s₂).length := by
        simp only [List.length_append, List.length_cons]
        omega
      have hget_m : (s₁ ++ a :: s₂)[m]'hm_lt = a := by
        simpa using hget
      by_cases hm_s₁ : m < s₁.length
      · rw [List.getElem_append_left hm_s₁] at hget_m
        exact False.elim (hs₁ (hget_m ▸ List.getElem_mem hm_s₁))
      · by_cases hm_eq : m = s₁.length
        · exact Or.inr (by omega)
        · have hm_ge : s₁.length ≤ m := Nat.le_of_not_lt hm_s₁
          rw [List.getElem_append_right hm_ge] at hget_m
          obtain ⟨d, hd⟩ : ∃ d, m - s₁.length = d + 1 := ⟨m - s₁.length - 1, by omega⟩
          have hd_lt : d < s₂.length := by
            simp only [List.length_append, List.length_cons] at hm_lt
            omega
          have hget_d : s₂[d]'hd_lt = a := by
            simpa [hd] using hget_m
          exact False.elim (hs₂ (hget_d ▸ List.getElem_mem hd_lt))
  · rintro (rfl | rfl)
    · exact ⟨by omega, by omega, rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      change (s₁ ++ a :: s₂)[s₁.length]'(by simp) = a
      rw [List.getElem_append_right (le_refl _)]
      simp

/-- In `p = [a] ++ s₁ ++ [a] ++ s₂` with `a ∉ s₁` and `a ∉ s₂`, $\mathrm{ind}_p^2(a) = |s₁| + 2$. -/
theorem indSingletonNth_two_occ_second {a : A} {s₁ s₂ : List A} (hs₁ : a ∉ s₁) (hs₂ : a ∉ s₂) :
    indSingletonNth ([a] ++ s₁ ++ [a] ++ s₂) a 2 = s₁.length + 2 := by
  rw [indSingletonNth_def]
  rw [indSingleton_two_occ hs₁ hs₂, sort_pair_of_lt (by omega)]
  rfl

omit [DecidableEq A] in
theorem subword_two_occ_left_closed (a : A) (s₁ s₂ : List A) :
    subword ([a] ++ s₁ ++ [a] ++ s₂) 1 (s₁.length + 2) = [a] ++ s₁ ++ [a] := by
  rw [subword_one_left]
  have hlen : ([a] ++ s₁ ++ [a]).length = s₁.length + 2 := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [← hlen, List.take_left]

omit [DecidableEq A] in
theorem subword_two_occ_right_closed (a : A) (s₁ s₂ : List A) :
    subword ([a] ++ s₁ ++ [a] ++ s₂) (s₁.length + 2) ([a] ++ s₁ ++ [a] ++ s₂).length =
      a :: s₂ := by
  have hle : s₁.length + 2 ≤ ([a] ++ s₁ ++ [a] ++ s₂).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [subword_to_end _ (by omega) hle]
  have hassoc : [a] ++ s₁ ++ [a] ++ s₂ = ([a] ++ s₁) ++ (a :: s₂) := by
    simp [List.append_assoc]
  have hlen : ([a] ++ s₁).length = s₁.length + 2 - 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hassoc, ← hlen, List.drop_left]

omit [DecidableEq A] in
theorem subword_two_occ_right_open (a : A) (s₁ s₂ : List A) :
    subword ([a] ++ s₁ ++ [a] ++ s₂) (s₁.length + 3) ([a] ++ s₁ ++ [a] ++ s₂).length = s₂ := by
  cases s₂ with
  | nil =>
    rw [subword_to_end_of_gt]
    simp
  | cons b bs =>
    have hle : s₁.length + 3 ≤ ([a] ++ s₁ ++ [a] ++ (b :: bs)).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [subword_to_end _ (by omega) hle]
    have hlen : ([a] ++ s₁ ++ [a]).length = s₁.length + 3 - 1 := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [← hlen, List.drop_left]

omit [DecidableEq A] in
theorem subword_two_occ_left_open (a : A) (s₁ s₂ : List A) :
    subword ([a] ++ s₁ ++ [a] ++ s₂) 1 (s₁.length + 1) = a :: s₁ := by
  rw [subword_one_left]
  have hassoc : [a] ++ s₁ ++ [a] ++ s₂ = (a :: s₁) ++ ([a] ++ s₂) := by
    simp [List.append_assoc]
  have hlen : (a :: s₁).length = s₁.length + 1 := by simp
  rw [hassoc, ← hlen, List.take_left]

/-- **Lemma 3.3** (`proofs.tex`, lines 27–29):
If `p` satisfies $|p| = 2N(p) + 1$, is not sorted after applying $\phi_{aba}^{N(p)-1}$, and
satisfies $|\mathrm{ind}_p(p_1)| = 2$, then $\mathrm{mcount}(p_{[1:\mathrm{ind}_p^2(p_1)]}) \le 2$
and $\mathrm{mcount}(p_{[\mathrm{ind}_p^2(p_1):|p|]}) \le 2$. -/
theorem lemma_3_3 {p : List A}
    (hlen : p.length = 2 * numAlphabets p + 1)
    (hunsort : ¬ IsSorted (phiAbaIter (numAlphabets p - 1) p))
    (hp₁ : (indSingleton p (p[0]'(by omega))).card = 2) :
    mcount (subword p 1 (indNth p ({p[0]'(by omega)} : Set A) 2)) ≤ 2 ∧
      mcount (subword p (indNth p ({p[0]'(by omega)} : Set A) 2) p.length) ≤ 2 := by
  have hN : 3 ≤ numAlphabets p := three_le_numAlphabets_of_unsorted hunsort
  have hC0 : clumpedCount p = 0 := by
    simpa using corollary_2_3 hunsort (Nat.zero_le _)
  have hC1 : clumpedCount (phiAba p) = 1 := by
    simpa using corollary_2_3 hunsort (by omega : 1 ≤ numAlphabets p)
  obtain ⟨aStar, ⟨haStar_mem, haStar_card, hother⟩, _⟩ := lemma_3_2 hlen hunsort
  rw [card_indSingleton] at haStar_card hp₁
  cases p with
  | nil => simp at hlen
  | cons p₁ rest =>
    simp only [List.getElem_cons_zero] at hp₁ ⊢
    obtain ⟨s₁, s₂, hp₁s₁, hp₁s₂, hp_split⟩ := split_two_occ_cons hp₁
    have haStar_ne : aStar ≠ p₁ := fun h ↦ by
      rw [h] at haStar_card
      omega
    have hsum_aStar : s₁.count aStar + s₂.count aStar = 3 :=
      (count_two_occ_split hp_split haStar_ne).symm.trans haStar_card
    have hphi_p : phiAba (p₁ :: rest) = phiAba s₁ ++ phiAba s₂ ++ [p₁, p₁] := by
      rw [hp_split]
      exact phiAba_two_occ hp₁s₁ hp₁s₂
    have hcl_p₁ : IsClumped (phiAba (p₁ :: rest)) p₁ := by
      rw [hphi_p, isClumped_iff_exists_replicate]
      refine ⟨phiAba s₁ ++ phiAba s₂, [], 2, ?_, by simp, by simp⟩
      rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
      exact ⟨hp₁s₁, hp₁s₂⟩
    have hno_other_cl : ∀ z ∈ p₁ :: rest, IsClumped (phiAba (p₁ :: rest)) z → z = p₁ := by
      intro z hz hclz
      by_contra hne
      let S2 : Finset A := {z, p₁}
      have hsub : S2 ⊆ (phiAba (p₁ :: rest)).toFinset.filter
          (fun y ↦ IsClumped (phiAba (p₁ :: rest)) y) := by
        intro y hy
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
        rcases hy with rfl | rfl
        · exact ⟨hz, hclz⟩
        · exact ⟨List.mem_cons_self, hcl_p₁⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle
      change 2 ≤ clumpedCount (phiAba (p₁ :: rest)) at hle
      omega
    have hs₁_aStar : s₁.count aStar ≤ 2 := by
      by_contra hgt
      have hs₁_3 : s₁.count aStar = 3 := by omega
      have ha_not_s₂ : aStar ∉ s₂ := List.count_eq_zero.mp (by omega)
      have ha_in_s₁ : aStar ∈ s₁ := List.count_pos_iff.mp (by omega)
      by_cases hcl_s₁ : IsClumped s₁ aStar
      · have hcl_p : IsClumped (p₁ :: rest) aStar := by
          rw [hp_split]
          have h := isClumped_append_around_of_not_mem (pre := [p₁]) (post := [p₁] ++ s₂)
            (by simp [haStar_ne]) (by simp [haStar_ne, ha_not_s₂]) hcl_s₁
          simpa [List.append_assoc] using h
        have hpos : 0 < clumpedCount (p₁ :: rest) :=
          Finset.card_pos.mpr ⟨aStar, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr haStar_mem, hcl_p⟩⟩
        omega
      · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
          exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hcl_s₁ (hs aStar ha_in_s₁))
        have hz_cl : IsClumped (phiAba s₁) z := isClumped_phiAba_leftmostNonClumped hz_eq
        have hz_ge2 : 2 ≤ s₁.count z := count_ge_two_of_not_isClumped hz_not_cl
        have hzp₁ : z ≠ p₁ := fun h ↦ hp₁s₁ (h ▸ hz_mem)
        have hz_not_s₂ : z ∉ s₂ := by
          by_cases hza : z = aStar
          · exact hza ▸ ha_not_s₂
          · have hz_p2 : (p₁ :: rest).count z = 2 := by
              have h := hother z (hp_split ▸ by simp [hz_mem]) hza
              rwa [card_indSingleton] at h
            have hsum_z := (count_two_occ_split hp_split hzp₁).symm.trans hz_p2
            exact List.count_eq_zero.mp (by omega)
        have hcl_tot : IsClumped (phiAba (p₁ :: rest)) z := by
          have hassoc : phiAba (p₁ :: rest) = [] ++ phiAba s₁ ++ (phiAba s₂ ++ [p₁, p₁]) := by
            simp [hphi_p, List.append_assoc]
          rw [hassoc]
          exact isClumped_append_around_of_not_mem (by simp)
            (by simp [hz_not_s₂, hzp₁]) hz_cl
        exact hzp₁ (hno_other_cl z (hp_split ▸ by simp [hz_mem]) hcl_tot)
    have hs₂_aStar : s₂.count aStar ≤ 2 := by
      by_contra hgt
      have hs₂_3 : s₂.count aStar = 3 := by omega
      have ha_not_s₁ : aStar ∉ s₁ := List.count_eq_zero.mp (by omega)
      have ha_in_s₂ : aStar ∈ s₂ := List.count_pos_iff.mp (by omega)
      by_cases hcl_s₂ : IsClumped s₂ aStar
      · have hcl_p : IsClumped (p₁ :: rest) aStar := by
          rw [hp_split]
          have h := isClumped_append_around_of_not_mem (pre := [p₁] ++ s₁ ++ [p₁]) (post := [])
            (by simp [haStar_ne, ha_not_s₁]) (by simp) hcl_s₂
          simpa [List.append_assoc] using h
        have hpos : 0 < clumpedCount (p₁ :: rest) :=
          Finset.card_pos.mpr ⟨aStar, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr haStar_mem, hcl_p⟩⟩
        omega
      · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
          exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hcl_s₂ (hs aStar ha_in_s₂))
        have hz_cl : IsClumped (phiAba s₂) z := isClumped_phiAba_leftmostNonClumped hz_eq
        have hz_ge2 : 2 ≤ s₂.count z := count_ge_two_of_not_isClumped hz_not_cl
        have hzp₁ : z ≠ p₁ := fun h ↦ hp₁s₂ (h ▸ hz_mem)
        have hz_not_s₁ : z ∉ s₁ := by
          by_cases hza : z = aStar
          · exact hza ▸ ha_not_s₁
          · have hz_p2 : (p₁ :: rest).count z = 2 := by
              have h := hother z (hp_split ▸ by simp [hz_mem]) hza
              rwa [card_indSingleton] at h
            have hsum_z := (count_two_occ_split hp_split hzp₁).symm.trans hz_p2
            exact List.count_eq_zero.mp (by omega)
        have hcl_tot : IsClumped (phiAba (p₁ :: rest)) z := by
          rw [hphi_p]
          exact isClumped_append_around_of_not_mem
            (by rwa [mem_phiAba]) (by simp [hzp₁]) hz_cl
        exact hzp₁ (hno_other_cl z (hp_split ▸ by simp [hz_mem]) hcl_tot)
    rw [indNth_singleton, hp_split, indSingletonNth_two_occ_second hp₁s₁ hp₁s₂,
      subword_two_occ_left_closed, subword_two_occ_right_closed]
    refine ⟨(mcount_le_iff _ 2).mpr fun c ↦ ?_, (mcount_le_iff _ 2).mpr fun c ↦ ?_⟩
    · rw [card_indSingleton]
      by_cases hcp₁ : c = p₁
      · subst hcp₁
        simp [List.count_append, List.count_eq_zero_of_not_mem hp₁s₁]
      · have hp₁c : p₁ ≠ c := Ne.symm hcp₁
        have hc_eq : ([p₁] ++ s₁ ++ [p₁]).count c = s₁.count c := by
          simp [List.count_append, hp₁c]
        rw [hc_eq]
        by_cases hca : c = aStar
        · subst hca
          exact hs₁_aStar
        · by_cases hcp : c ∈ p₁ :: rest
          · have hc2 : (p₁ :: rest).count c = 2 := by
              have h := hother c hcp hca
              rwa [card_indSingleton] at h
            have hsum_c := (count_two_occ_split hp_split hcp₁).symm.trans hc2
            omega
          · have hc0 := (count_two_occ_split hp_split hcp₁).symm.trans
              (List.count_eq_zero_of_not_mem hcp)
            omega
    · rw [card_indSingleton]
      by_cases hcp₁ : c = p₁
      · subst hcp₁
        simp [List.count_eq_zero_of_not_mem hp₁s₂]
      · have hp₁c : p₁ ≠ c := Ne.symm hcp₁
        have hc_eq : (p₁ :: s₂).count c = s₂.count c := by
          simp [hp₁c]
        rw [hc_eq]
        by_cases hca : c = aStar
        · subst hca
          exact hs₂_aStar
        · by_cases hcp : c ∈ p₁ :: rest
          · have hc2 : (p₁ :: rest).count c = 2 := by
              have h := hother c hcp hca
              rwa [card_indSingleton] at h
            have hsum_c := (count_two_occ_split hp_split hcp₁).symm.trans hc2
            omega
          · have hc0 := (count_two_occ_split hp_split hcp₁).symm.trans
              (List.count_eq_zero_of_not_mem hcp)
            omega

end Lemma32AndLemma33

section TruncAndDoubleDistanceHelpers

variable {A : Type*} [DecidableEq A]

theorem length_trunc_le (q : List A) : (trunc q).length ≤ q.length := by
  induction q with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      simp only [List.length_cons] at ih ⊢
      by_cases hab : a = b
      · simp only [trunc_cons_cons, hab, ↓reduceIte]
        omega
      · simp only [trunc_cons_cons, hab, ↓reduceIte, List.length_cons]
        omega

theorem trunc_eq_self_of_length_eq {q : List A} (h : (trunc q).length = q.length) :
    trunc q = q := by
  induction q with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      by_cases hab : a = b
      · simp only [trunc_cons_cons, hab, ↓reduceIte, List.length_cons] at h
        have hle := length_trunc_le (b :: rest)
        simp only [List.length_cons] at hle
        omega
      · simp only [trunc_cons_cons, hab, ↓reduceIte, List.length_cons] at h ⊢
        refine congrArg (a :: ·) (ih ?_)
        simp only [List.length_cons]
        omega

theorem trunc_of_nodup {u : List A} (hu : u.Nodup) : trunc u = u := by
  induction u with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      rw [List.nodup_cons] at hu
      have hab : a ≠ b := fun h ↦ hu.1 (h ▸ List.mem_cons_self)
      simp [trunc_cons_cons, hab, ih hu.2]

theorem trunc_double_of_nodup {u : List A} (hu : u.Nodup) (hlen : 2 ≤ u.length) :
    trunc (u ++ u) = u ++ u := by
  have hdisj : ∀ z, u.getLast? = some z → u.head? ≠ some z := by
    intro z hlast hhead
    rcases u with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [List.nodup_cons] at hu
      have hmem : x ∈ y :: xs := List.mem_of_getLast? (by simpa using hlast)
      exact hu.1 hmem
  rw [trunc_append_of_disjoint_boundary u u hdisj, trunc_of_nodup hu]

theorem trunc_mid_two_end_two (pre post : List A) {a p₁ : A}
    (hp₁_pre : p₁ ∉ pre) (hp₁_post : p₁ ∉ post) (hp₁a : p₁ ≠ a) :
    trunc (pre ++ [a, a] ++ post ++ [p₁, p₁]) = trunc (pre ++ [a] ++ post) ++ [p₁] := by
  let left := pre ++ [a, a] ++ post
  have hlast : ∀ z, left.getLast? = some z → ([p₁, p₁] : List A).head? ≠ some z := by
    intro z hz hhd
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hmem : p₁ ∈ left := List.mem_of_getLast? hz
    simp only [left, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h1 | (heq1 | heq2)) | h2
    · exact hp₁_pre h1
    · exact hp₁a heq1
    · exact hp₁a heq2
    · exact hp₁_post h2
  have h1 : trunc (left ++ [p₁, p₁]) = trunc left ++ [p₁] := by
    rw [trunc_append_of_disjoint_boundary left [p₁, p₁] hlast]
    simp [trunc_cons_cons]
  have h2 : trunc left = trunc (pre ++ [a] ++ post) := by
    have hleft_eq : left = pre ++ (a :: a :: post) := by simp [left, List.append_assoc]
    have hright_eq : pre ++ [a] ++ post = pre ++ (a :: post) := by simp [List.append_assoc]
    rw [hleft_eq, hright_eq, ← trunc_append_trunc_right pre (a :: a :: post)]
    have haa : trunc (a :: a :: post) = trunc (a :: post) := by simp [trunc_cons_cons]
    rw [haa, trunc_append_trunc_right]
  rw [h2] at h1
  simpa [left, List.append_assoc] using h1

omit [DecidableEq A] in
/-- In a square `q = v ++ v` with `v.Nodup` and `v.length = k`, any two positions `i < j` with
equal entries satisfy `j = i + k`. -/
theorem eq_shift_of_double_nodup {q v : List A} {k i j : ℕ}
    (hq : q = v ++ v) (hv : v.Nodup) (hk : v.length = k)
    (hij : i < j) (hj : j < q.length)
    (heq : q[i]'(lt_trans hij hj) = q[j]'hj) :
    j = i + k := by
  subst hq hk
  simp only [List.length_append] at hj
  by_cases hj_lt : j < v.length
  · have hi_lt : i < v.length := lt_trans hij hj_lt
    rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt, hv.getElem_inj_iff] at heq
    omega
  · by_cases hi_lt : i < v.length
    · rw [List.getElem_append_left hi_lt,
        List.getElem_append_right (Nat.le_of_not_lt hj_lt), hv.getElem_inj_iff] at heq
      omega
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi_lt),
        List.getElem_append_right (Nat.le_of_not_lt hj_lt), hv.getElem_inj_iff] at heq
      omega

/-- If `leftmostNonClumped (s ++ rest) = some z` and some `c ∈ s` is not clumped in `s ++ rest`,
then `z ∈ s`. -/
theorem mem_prefix_of_leftmostNonClumped {s rest : List A} {z c : A}
    (hz : leftmostNonClumped (s ++ rest) = some z)
    (hc_mem : c ∈ s) (hc_not_cl : ¬ IsClumped (s ++ rest) c) :
    z ∈ s := by
  let pred : A → Bool := fun x ↦ !decide (IsClumped (s ++ rest) x)
  have hfind : (s ++ rest).find? pred = some z := hz
  rw [List.find?_append] at hfind
  cases hs_find : s.find? pred with
  | none =>
    have hfalse : pred c = false :=
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hs_find c hc_mem)
    by_cases hcl : IsClumped (s ++ rest) c
    · exact False.elim (hc_not_cl hcl)
    · simp [pred, hcl] at hfalse
  | some w =>
    rw [hs_find] at hfind
    have hwz : w = z := Option.some.inj hfind
    subst hwz
    exact List.mem_of_find?_eq_some hs_find

/-- Decomposes a word `u` with `u.count a = 2` as `s₁ ++ [a] ++ s₂ ++ [a] ++ s₃`. -/
theorem split_two_occ_general {u : List A} {a : A} (hc : u.count a = 2) :
    ∃ s₁ s₂ s₃ : List A, a ∉ s₁ ∧ a ∉ s₂ ∧ a ∉ s₃ ∧
      u = s₁ ++ [a] ++ s₂ ++ [a] ++ s₃ := by
  have ha1 : a ∈ u := List.count_pos_iff.mp (by omega)
  obtain ⟨s₁, rem, hs₁, rfl⟩ := exists_first_split_of_mem ha1
  have hrem_c : (a :: rem).count a = 2 := by
    simp only [List.count_append, List.count_eq_zero_of_not_mem hs₁, Nat.zero_add] at hc
    exact hc
  obtain ⟨s₂, s₃, hs₂, hs₃, hrem_eq⟩ := split_two_occ_cons hrem_c
  refine ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, ?_⟩
  rw [hrem_eq]
  simp [List.append_assoc]

end TruncAndDoubleDistanceHelpers

section SharedBlockStructureAndPairs

variable {A : Type*} [DecidableEq A]

/-- When `p = [p₁] ++ s₁ ++ [p₁] ++ u` (`p₁ ∉ s₁`, `p₁ ∉ u`) has `clumpedCount p = 0` and
`clumpedCount (phiAba p) = 1`: if `u.count aStar = 1` then `u.Nodup`, and if `s₁.count aStar = 1`
then `s₁.Nodup`. -/
theorem nodup_side_of_aStar_count_one {p s₁ u : List A} {p₁ aStar : A}
    (hp_split : p = [p₁] ++ s₁ ++ [p₁] ++ u)
    (hp₁s₁ : p₁ ∉ s₁) (hp₁u : p₁ ∉ u)
    (hC0 : clumpedCount p = 0) (hC1 : clumpedCount (phiAba p) = 1)
    (hother : ∀ a ∈ p, a ≠ aStar → p.count a = 2) :
    (u.count aStar = 1 → u.Nodup) ∧ (s₁.count aStar = 1 → s₁.Nodup) := by
  have hphi_p : phiAba p = phiAba s₁ ++ phiAba u ++ [p₁, p₁] := by
    rw [hp_split]
    exact phiAba_two_occ hp₁s₁ hp₁u
  have hcl_p₁ : IsClumped (phiAba p) p₁ := by
    rw [hphi_p, isClumped_iff_exists_replicate]
    refine ⟨phiAba s₁ ++ phiAba u, [], 2, ?_, by simp, by simp⟩
    rw [List.mem_append, mem_phiAba, mem_phiAba, not_or]
    exact ⟨hp₁s₁, hp₁u⟩
  have hno_other : ∀ z ∈ p, IsClumped (phiAba p) z → z = p₁ := by
    intro z hz hclz
    by_contra hne
    let S2 : Finset A := {z, p₁}
    have hsub : S2 ⊆ (phiAba p).toFinset.filter (fun y ↦ IsClumped (phiAba p) y) := by
      intro y hy
      simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, List.mem_toFinset, mem_phiAba]
      rcases hy with rfl | rfl
      · exact ⟨hz, hclz⟩
      · exact ⟨hp_split ▸ by simp, hcl_p₁⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    change 2 ≤ clumpedCount (phiAba p) at hle
    omega
  refine ⟨fun hu1 ↦ ?_, fun hs1 ↦ ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro c
    by_cases hcu : c ∈ u
    · by_cases hca : c = aStar
      · subst hca
        omega
      · have hcp₁ : c ≠ p₁ := fun h ↦ hp₁u (h ▸ hcu)
        have hsum_c : s₁.count c + u.count c = 2 :=
          (count_two_occ_split hp_split hcp₁).symm.trans
            (hother c (hp_split ▸ by simp [hcu]) hca)
        by_contra hgt1
        have hcs₁_not : c ∉ s₁ := List.count_eq_zero.mp (by omega)
        by_cases hcl_u : IsClumped u c
        · have hcl_p : IsClumped p c := by
            rw [hp_split]
            have h := isClumped_append_around_of_not_mem (pre := [p₁] ++ s₁ ++ [p₁]) (post := [])
              (by simp [hcp₁, hcs₁_not]) (by simp) hcl_u
            simpa [List.append_assoc] using h
          have hpos : 0 < clumpedCount p :=
            Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (hp_split ▸ by simp [hcu]), hcl_p⟩⟩
          omega
        · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
            exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hcl_u (hs c hcu))
          have hz_cl : IsClumped (phiAba u) z := isClumped_phiAba_leftmostNonClumped hz_eq
          have hz_ge2 : 2 ≤ u.count z := count_ge_two_of_not_isClumped hz_not_cl
          have hza : z ≠ aStar := fun h ↦ by
            rw [h] at hz_ge2
            omega
          have hzp₁ : z ≠ p₁ := fun h ↦ hp₁u (h ▸ hz_mem)
          have hsum_z : s₁.count z + u.count z = 2 :=
            (count_two_occ_split hp_split hzp₁).symm.trans
              (hother z (hp_split ▸ by simp [hz_mem]) hza)
          have hzs₁_not : z ∉ s₁ := List.count_eq_zero.mp (by omega)
          have hcl_tot : IsClumped (phiAba p) z := by
            rw [hphi_p]
            exact isClumped_append_around_of_not_mem
              (by rwa [mem_phiAba]) (by simp [hzp₁]) hz_cl
          exact hzp₁ (hno_other z (hp_split ▸ by simp [hz_mem]) hcl_tot)
    · simp [List.count_eq_zero_of_not_mem hcu]
  · rw [List.nodup_iff_count_le_one]
    intro c
    by_cases hcs₁ : c ∈ s₁
    · by_cases hca : c = aStar
      · subst hca
        omega
      · have hcp₁ : c ≠ p₁ := fun h ↦ hp₁s₁ (h ▸ hcs₁)
        have hsum_c : s₁.count c + u.count c = 2 :=
          (count_two_occ_split hp_split hcp₁).symm.trans
            (hother c (hp_split ▸ by simp [hcs₁]) hca)
        by_contra hgt1
        have hcu_not : c ∉ u := List.count_eq_zero.mp (by omega)
        by_cases hcl_s₁ : IsClumped s₁ c
        · have hcl_p : IsClumped p c := by
            rw [hp_split]
            have h := isClumped_append_around_of_not_mem (pre := [p₁]) (post := [p₁] ++ u)
              (by simp [hcp₁]) (by simp [hcp₁, hcu_not]) hcl_s₁
            simpa [List.append_assoc] using h
          have hpos : 0 < clumpedCount p :=
            Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (hp_split ▸ by simp [hcs₁]), hcl_p⟩⟩
          omega
        · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
            exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hcl_s₁ (hs c hcs₁))
          have hz_cl : IsClumped (phiAba s₁) z := isClumped_phiAba_leftmostNonClumped hz_eq
          have hz_ge2 : 2 ≤ s₁.count z := count_ge_two_of_not_isClumped hz_not_cl
          have hza : z ≠ aStar := fun h ↦ by
            rw [h] at hz_ge2
            omega
          have hzp₁ : z ≠ p₁ := fun h ↦ hp₁s₁ (h ▸ hz_mem)
          have hsum_z : s₁.count z + u.count z = 2 :=
            (count_two_occ_split hp_split hzp₁).symm.trans
              (hother z (hp_split ▸ by simp [hz_mem]) hza)
          have hzu_not : z ∉ u := List.count_eq_zero.mp (by omega)
          have hcl_tot : IsClumped (phiAba p) z := by
            have hassoc : phiAba p = [] ++ phiAba s₁ ++ (phiAba u ++ [p₁, p₁]) := by
              simp [hphi_p, List.append_assoc]
            rw [hassoc]
            exact isClumped_append_around_of_not_mem (by simp)
              (by simp [hzu_not, hzp₁]) hz_cl
          exact hzp₁ (hno_other z (hp_split ▸ by simp [hz_mem]) hcl_tot)
    · simp [List.count_eq_zero_of_not_mem hcs₁]

/-- Shared decomposition of `u = t₁ ++ [aStar] ++ t₂ ++ [aStar] ++ t₃` inside `p = pre ++ u ++ post`
when `clumpedCount p = 0`, every `c ≠ aStar` in `u` has `p.count c = 2`, and no `z ≠ aStar` with
`2 ≤ u.count z` can be clumped in `phiAba u`. -/
theorem two_aStar_block_phiAba {p pre u post t₁ t₂ t₃ : List A} {aStar : A}
    (hp_eq : p = pre ++ u ++ post)
    (hu_eq : u = t₁ ++ [aStar] ++ t₂ ++ [aStar] ++ t₃)
    (ht₁ : aStar ∉ t₁) (ht₂ : aStar ∉ t₂) (ht₃ : aStar ∉ t₃)
    (hC0 : clumpedCount p = 0)
    (hp_cnt2 : ∀ c ∈ u, c ≠ aStar → p.count c = 2)
    (hu_cl_contra : ∀ z ∈ u, z ≠ aStar → 2 ≤ u.count z → ¬ IsClumped (phiAba u) z) :
    t₁.Nodup ∧ t₂.Nodup ∧ t₃.Nodup ∧ (∀ c ∈ t₁, c ∉ t₂ ++ t₃) ∧
      phiAba u = rev t₂ ++ rev t₃ ++ [aStar, aStar] ++ rev t₁ := by
  have hu_cnt_sum : ∀ c, c ≠ aStar → u.count c = t₁.count c + t₂.count c + t₃.count c := by
    intro c hca
    have hac : ([aStar] : List A).count c = 0 := List.count_eq_zero_of_not_mem (by simp [hca])
    simp only [hu_eq, List.count_append, hac]
    omega
  have hp_cnt_sum : ∀ c, c ≠ aStar →
      p.count c = pre.count c + t₁.count c + t₂.count c + t₃.count c + post.count c := by
    intro c hca
    simp only [hp_eq, List.count_append, hu_cnt_sum c hca]
    omega
  have ht₁_disj : ∀ c ∈ t₁, c ∉ t₂ ++ t₃ := by
    intro c hc₁ hc₂₃
    have hca : c ≠ aStar := fun h ↦ ht₁ (h ▸ hc₁)
    have hnot_cl_u : ¬ IsClumped u c := by
      have hu_assoc : u = t₁ ++ [aStar] ++ (t₂ ++ [aStar] ++ t₃) := by
        simp [hu_eq, List.append_assoc]
      rw [hu_assoc]
      have hc_right : c ∈ t₂ ++ [aStar] ++ t₃ := by
        rcases List.mem_append.mp hc₂₃ with hc₂ | hc₃
        · exact List.mem_append_left _ (List.mem_append_left _ hc₂)
        · exact List.mem_append_right _ hc₃
      exact not_isClumped_of_mem_sep hc₁ hc_right List.mem_cons_self hca.symm
    obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
      exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hnot_cl_u (hs c (hu_eq ▸ by simp [hc₁])))
    have hu_pfx : u = t₁ ++ ([aStar] ++ t₂ ++ [aStar] ++ t₃) := by
      simp [hu_eq, List.append_assoc]
    have hz_t₁ : z ∈ t₁ :=
      mem_prefix_of_leftmostNonClumped (hu_pfx ▸ hz_eq) hc₁ (hu_pfx ▸ hnot_cl_u)
    have hza : z ≠ aStar := fun h ↦ ht₁ (h ▸ hz_t₁)
    exact hu_cl_contra z hz_mem hza (count_ge_two_of_not_isClumped hz_not_cl)
      (isClumped_phiAba_leftmostNonClumped hz_eq)
  have ht₁_nd : t₁.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro c
    by_cases hc₁ : c ∈ t₁
    · have hca : c ≠ aStar := fun h ↦ ht₁ (h ▸ hc₁)
      have hc_u : c ∈ u := hu_eq ▸ by simp [hc₁]
      have hc_p2 := (hp_cnt_sum c hca).symm.trans (hp_cnt2 c hc_u hca)
      by_contra hgt1
      have hc_pre : c ∉ pre := List.count_eq_zero.mp (by omega)
      have hc_t₂ : c ∉ t₂ := List.count_eq_zero.mp (by omega)
      have hc_t₃ : c ∉ t₃ := List.count_eq_zero.mp (by omega)
      have hc_post : c ∉ post := List.count_eq_zero.mp (by omega)
      by_cases hcl_t₁ : IsClumped t₁ c
      · have hcl_p : IsClumped p c := by
          have hp_assoc : p = pre ++ t₁ ++ ([aStar] ++ t₂ ++ [aStar] ++ t₃ ++ post) := by
            simp [hp_eq, hu_eq, List.append_assoc]
          rw [hp_assoc]
          exact isClumped_append_around_of_not_mem hc_pre
            (by simp [hca, hc_t₂, hc_t₃, hc_post]) hcl_t₁
        have hpos : 0 < clumpedCount p :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (hp_eq ▸ by simp [hc_u]), hcl_p⟩⟩
        omega
      · have hu_pfx : u = t₁ ++ ([aStar] ++ t₂ ++ [aStar] ++ t₃) := by
          simp [hu_eq, List.append_assoc]
        have hnot_cl_u : ¬ IsClumped u c := fun hc_cl ↦
          hcl_t₁ (isClumped_of_append_left (hu_pfx ▸ hc_cl))
        obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
          exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hnot_cl_u (hs c hc_u))
        have hz_t₁ : z ∈ t₁ :=
          mem_prefix_of_leftmostNonClumped (hu_pfx ▸ hz_eq) hc₁ (hu_pfx ▸ hnot_cl_u)
        have hza : z ≠ aStar := fun h ↦ ht₁ (h ▸ hz_t₁)
        exact hu_cl_contra z hz_mem hza (count_ge_two_of_not_isClumped hz_not_cl)
          (isClumped_phiAba_leftmostNonClumped hz_eq)
    · simp [List.count_eq_zero_of_not_mem hc₁]
  have hphi_u_mid : phiAba u = phiAba t₂ ++ phiAba t₃ ++ [aStar, aStar] ++ rev t₁ := by
    have hu_pfx : u = t₁ ++ ([aStar] ++ t₂ ++ [aStar] ++ t₃) := by
      simp [hu_eq, List.append_assoc]
    have hdisj' : ∀ x ∈ t₁, x ∉ [aStar] ++ t₂ ++ [aStar] ++ t₃ := by
      intro x hx
      have hxa : x ≠ aStar := fun h ↦ ht₁ (h ▸ hx)
      have hx₂₃ := ht₁_disj x hx
      rw [List.mem_append, not_or] at hx₂₃
      simp [hxa, hx₂₃.1, hx₂₃.2]
    rw [hu_pfx, phiAba_nodup_append_disjoint ht₁_nd hdisj', phiAba_two_occ ht₂ ht₃]
  have ht₂_nd : t₂.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro c
    by_cases hc₂ : c ∈ t₂
    · have hca : c ≠ aStar := fun h ↦ ht₂ (h ▸ hc₂)
      have hc_u : c ∈ u := hu_eq ▸ by simp [hc₂]
      have hc_p2 := (hp_cnt_sum c hca).symm.trans (hp_cnt2 c hc_u hca)
      by_contra hgt1
      have hc_pre : c ∉ pre := List.count_eq_zero.mp (by omega)
      have hc_t₁ : c ∉ t₁ := List.count_eq_zero.mp (by omega)
      have hc_t₃ : c ∉ t₃ := List.count_eq_zero.mp (by omega)
      have hc_post : c ∉ post := List.count_eq_zero.mp (by omega)
      by_cases hcl_t₂ : IsClumped t₂ c
      · have hcl_p : IsClumped p c := by
          have hp_assoc : p = (pre ++ t₁ ++ [aStar]) ++ t₂ ++ ([aStar] ++ t₃ ++ post) := by
            simp [hp_eq, hu_eq, List.append_assoc]
          rw [hp_assoc]
          exact isClumped_append_around_of_not_mem (by simp [hc_pre, hc_t₁, hca])
            (by simp [hca, hc_t₃, hc_post]) hcl_t₂
        have hpos : 0 < clumpedCount p :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (hp_eq ▸ by simp [hc_u]), hcl_p⟩⟩
        omega
      · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
          exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hcl_t₂ (hs c hc₂))
        have hz_cl : IsClumped (phiAba t₂) z := isClumped_phiAba_leftmostNonClumped hz_eq
        have hz_ge2 : 2 ≤ t₂.count z := count_ge_two_of_not_isClumped hz_not_cl
        have hza : z ≠ aStar := fun h ↦ ht₂ (h ▸ hz_mem)
        have hz_u : z ∈ u := hu_eq ▸ by simp [hz_mem]
        have hz_p2 := (hp_cnt_sum z hza).symm.trans (hp_cnt2 z hz_u hza)
        have hz_t₁ : z ∉ t₁ := List.count_eq_zero.mp (by omega)
        have hz_t₃ : z ∉ t₃ := List.count_eq_zero.mp (by omega)
        have hu_z2 : 2 ≤ u.count z := by
          have h := hu_cnt_sum z hza
          omega
        have hcl_u : IsClumped (phiAba u) z := by
          have hassoc : phiAba u = [] ++ phiAba t₂ ++ (phiAba t₃ ++ [aStar, aStar] ++ rev t₁) := by
            simp [hphi_u_mid, List.append_assoc]
          rw [hassoc]
          exact isClumped_append_around_of_not_mem (by simp)
            (by simp [hz_t₃, hza, rev_def, hz_t₁]) hz_cl
        exact hu_cl_contra z hz_u hza hu_z2 hcl_u
    · simp [List.count_eq_zero_of_not_mem hc₂]
  have ht₃_nd : t₃.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro c
    by_cases hc₃ : c ∈ t₃
    · have hca : c ≠ aStar := fun h ↦ ht₃ (h ▸ hc₃)
      have hc_u : c ∈ u := hu_eq ▸ by simp [hc₃]
      have hc_p2 := (hp_cnt_sum c hca).symm.trans (hp_cnt2 c hc_u hca)
      by_contra hgt1
      have hc_pre : c ∉ pre := List.count_eq_zero.mp (by omega)
      have hc_t₁ : c ∉ t₁ := List.count_eq_zero.mp (by omega)
      have hc_t₂ : c ∉ t₂ := List.count_eq_zero.mp (by omega)
      have hc_post : c ∉ post := List.count_eq_zero.mp (by omega)
      by_cases hcl_t₃ : IsClumped t₃ c
      · have hcl_p : IsClumped p c := by
          have hp_assoc : p = (pre ++ t₁ ++ [aStar] ++ t₂ ++ [aStar]) ++ t₃ ++ post := by
            simp [hp_eq, hu_eq, List.append_assoc]
          rw [hp_assoc]
          exact isClumped_append_around_of_not_mem (by simp [hc_pre, hc_t₁, hca, hc_t₂])
            hc_post hcl_t₃
        have hpos : 0 < clumpedCount p :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (hp_eq ▸ by simp [hc_u]), hcl_p⟩⟩
        omega
      · obtain ⟨z, hz_eq, hz_mem, hz_not_cl⟩ :=
          exists_leftmostNonClumped_of_not_isSorted (fun hs ↦ hcl_t₃ (hs c hc₃))
        have hz_cl : IsClumped (phiAba t₃) z := isClumped_phiAba_leftmostNonClumped hz_eq
        have hz_ge2 : 2 ≤ t₃.count z := count_ge_two_of_not_isClumped hz_not_cl
        have hza : z ≠ aStar := fun h ↦ ht₃ (h ▸ hz_mem)
        have hz_u : z ∈ u := hu_eq ▸ by simp [hz_mem]
        have hz_p2 := (hp_cnt_sum z hza).symm.trans (hp_cnt2 z hz_u hza)
        have hz_t₁ : z ∉ t₁ := List.count_eq_zero.mp (by omega)
        have hz_t₂ : z ∉ t₂ := List.count_eq_zero.mp (by omega)
        have hu_z2 : 2 ≤ u.count z := by
          have h := hu_cnt_sum z hza
          omega
        have hcl_u : IsClumped (phiAba u) z := by
          have hassoc : phiAba u = phiAba t₂ ++ phiAba t₃ ++ ([aStar, aStar] ++ rev t₁) := by
            simp [hphi_u_mid, List.append_assoc]
          rw [hassoc]
          exact isClumped_append_around_of_not_mem (by rwa [mem_phiAba])
            (by simp [hza, rev_def, hz_t₁]) hz_cl
        exact hu_cl_contra z hz_u hza hu_z2 hcl_u
    · simp [List.count_eq_zero_of_not_mem hc₃]
  refine ⟨ht₁_nd, ht₂_nd, ht₃_nd, ht₁_disj, ?_⟩
  rw [hphi_u_mid, phiAba_nodup ht₂_nd, phiAba_nodup ht₃_nd]

/-- Finite set of strictly ordered pairs `(i, j)` with `0 ≤ i < j < N`, of size `N.choose 2`. -/
def orderedPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 < p.2

@[simp]
theorem mem_orderedPairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ orderedPairs N ↔ p.1 < p.2 ∧ p.2 < N := by
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem card_orderedPairs (N : ℕ) : (orderedPairs N).card = N.choose 2 := by
  induction N with
  | zero => simp [orderedPairs]
  | succ n ih =>
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun i ↦ (i, n), fun a b h ↦ (Prod.mk.inj h).1⟩
    have hsplit : orderedPairs (n + 1) = orderedPairs n ∪ (Finset.range n).map emb := by
      ext ⟨i, j⟩
      simp only [mem_orderedPairs, Finset.mem_union, Finset.mem_map, Finset.mem_range]
      refine ⟨fun ⟨hij, hj⟩ ↦ ?_, ?_⟩
      · by_cases hjn : j < n
        · exact Or.inl ⟨hij, hjn⟩
        · have hjeq : j = n := by omega
          subst hjeq
          exact Or.inr ⟨i, hij, rfl⟩
      · rintro (⟨hij, hjn⟩ | ⟨k, hkn, heq⟩)
        · exact ⟨hij, by omega⟩
        · have hk_eq : k = i ∧ n = j := Prod.mk.inj heq
          rcases hk_eq with ⟨rfl, rfl⟩
          exact ⟨hkn, by omega⟩
    have hdisj : Disjoint (orderedPairs n) ((Finset.range n).map emb) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [mem_orderedPairs] at h1
      rcases Finset.mem_map.mp h2 with ⟨k, _, heq⟩
      have hnj : n = j := (Prod.mk.inj heq).2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_map, Finset.card_range]
    change n.choose 2 + n = n.choose 1 + n.choose 2
    rw [Nat.choose_one_right, Nat.add_comm]

theorem cons_zero_range' {N : ℕ} (hN : 1 ≤ N) :
    0 :: List.range' 1 (N - 1) = List.range N := by
  rw [List.range_eq_range']
  conv_rhs => rw [show N = (N - 1) + 1 by omega]
  rfl

theorem split_range'_at_pair {N i j : ℕ} (hij : i < j) (hj : j < N) :
    let b := List.range' 1 (N - 1)
    b.take i ++ [i + 1] ++ ((b.drop (i + 1)).take (j - i - 1) ++
      (b.drop (i + 1)).drop (j - i - 1)) = b := by
  intro b
  rw [List.take_append_drop]
  have hi_len : i < b.length := by
    simp only [b, List.length_range']
    omega
  have hdrop : b.drop i = (i + 1) :: b.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi_len]
    simp only [b, List.getElem_range', List.cons.injEq, and_true]
    omega
  have htake := List.take_append_drop i b
  rw [hdrop] at htake
  simpa [List.append_assoc] using htake

end SharedBlockStructureAndPairs

end Papers.arxiv_2403_05113

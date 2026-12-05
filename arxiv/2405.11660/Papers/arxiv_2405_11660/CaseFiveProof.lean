module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lages, Pedro Lopes, "On a
   Conjecture by Hayashi on Finite Connected Quandles", arXiv:2405.11660,
   https://arxiv.org/abs/2405.11660, DOI: https://doi.org/10.26493/1855-3974.3529.4e5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11660.CaseSummaryAndSmall

/-!
# Hayashi's Conjecture for Profile Length Five and the Main Theorem

Formalization of Cases 1 and 5 of Section 3.3, Proposition 3.3 (`c = 5`), and Theorem 1.3
(`c ∈ {3, 4, 5}`, hence all `c ≤ 5`) of Lages and Lopes (`arXiv:2405.11660`), with concrete
non-degenerate connected quandle witnesses for `c = 2, 3, 4, 5` (standard Lean axioms).

Main declarations (`hayashi-AMC-rev2.tex`):
- Case 1 (`\label{Case1}`, Table 4): `case1_cycleQuandleTable`, `case1_table_clash`,
  `isHayashi_of_profile_length_five_case1`.
- Case 5 (`\label{Case5}`, Table 8): `case5_subcase_one_false`, `case5_subcase_two_false`,
  `case5_subcase_three_table`, `case5_subcase_three_false`,
  `isHayashi_of_profile_length_five_case5`.
- Proposition 3.3 & Theorem 1.3: `isHayashi_of_profile_length_five`,
  `hayashi_of_profile_length_in`, `hayashi_of_profile_length_le_five`, and concrete witnesses
  (`dihedralThree_isConnected`, `dihedralThree_isHayashi`, `dihedralFive_isHayashi`,
  `affineOrder12_isHayashi`, `affineOrder15_isHayashi`).
-/

public section

open scoped Quandles Finset

namespace Papers.arxiv_2405_11660

/-! ### Orbit, Fixed-Point, and Profile Helpers -/

section Helpers

private lemma lt5 {n : ℕ} (h : n = 5) {k : ℕ} (hk : k < 5 := by decide) : k < n := h ▸ hk

private lemma profile_zero_eq_one {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5) :
    (Quandle.profile Q hconn)[0]'(lt5 hlen) = 1 := by
  simpa [List.head_eq_getElem] using Quandle.head_profile_eq_one hconn

private lemma permOrbit_eq_of_closed {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x : α} {S : Finset α} (hx : x ∈ S)
    (hclosed : ∀ y ∈ S, σ y ∈ S) (hreach : ∀ y ∈ S, ∃ n : ℕ, (σ ^ n) x = y) :
    σ.permOrbit x = S := by
  ext y; constructor
  · intro hy; obtain ⟨k, hk, rfl⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hy; clear hk hy
    induction k with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
  · intro hy; obtain ⟨n, rfl⟩ := hreach y hy; exact Equiv.Perm.mem_permOrbit.mpr ⟨(n : ℤ), by simp⟩

private lemma permOrbit_eq_range_map {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) (k : ℕ) (hk : 0 < k) (hfix : (σ ^ k) x = x) :
    σ.permOrbit x = ((List.range k).map fun n ↦ (σ ^ n) x).toFinset := by
  refine permOrbit_eq_of_closed
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr hk, rfl⟩)) ?_
    (fun y hy ↦ by obtain ⟨n, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy); exact ⟨n, rfl⟩)
  intro y hy; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  rw [List.mem_range] at hn; rw [List.mem_toFinset, List.mem_map]
  by_cases hlt : n + 1 < k
  · exact ⟨n + 1, List.mem_range.mpr hlt, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  · refine ⟨0, List.mem_range.mpr hk, ?_⟩
    rw [show σ ((σ ^ n) x) = (σ ^ (n + 1)) x by rw [pow_succ', Equiv.Perm.mul_apply],
      show n + 1 = k by omega, hfix]; rfl

private lemma cycleLengths_eq_of_orbits {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (Os : List (Finset α))
    (hmem : ∀ O ∈ Os, O ∈ σ.orbitsFinset) (hnodup : Os.Nodup)
    (hsum : (Os.map Finset.card).sum = Fintype.card α)
    (hsort : (Os.map Finset.card).Pairwise (· ≤ ·)) :
    σ.cycleLengths = Os.map Finset.card := by
  have hsub : Os.toFinset ⊆ σ.orbitsFinset := fun O hO ↦ hmem O (List.mem_toFinset.mp hO)
  have hsum_all : ∑ O ∈ σ.orbitsFinset, O.card = Fintype.card α := by
    rw [← Equiv.Perm.sum_cycleLengths σ, Equiv.Perm.cycleLengths_def, ← Multiset.sum_coe,
      Multiset.sort_eq, ← Equiv.Perm.orbitsFinset_card_multiset_eq_parts σ]; rfl
  have hval : Os.toFinset.val = (Os : Multiset (Finset α)) := by
    simp [List.toFinset_val, List.dedup_eq_self.mpr hnodup]
  have hsum_os : ∑ O ∈ Os.toFinset, O.card = Fintype.card α := by
    rw [← hsum]; change (Os.toFinset.val.map Finset.card).sum = (Os.map Finset.card).sum
    rw [hval]; rfl
  have heq_set : Os.toFinset = σ.orbitsFinset := by
    by_contra hne
    obtain ⟨A, hA_mem, hA_not⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    obtain ⟨a, rfl⟩ := Equiv.Perm.mem_orbitsFinset.mp hA_mem
    have hlt := Finset.sum_lt_sum_of_subset hsub hA_mem hA_not
      (Finset.card_pos.mpr ⟨a, Equiv.Perm.self_mem_permOrbit σ a⟩) (fun _ _ _ ↦ Nat.zero_le _)
    omega
  rw [Equiv.Perm.cycleLengths_def,
    show σ.partition.parts = (Os.map Finset.card : Multiset ℕ) by
      rw [← Equiv.Perm.orbitsFinset_card_multiset_eq_parts σ, ← heq_set, hval]; rfl]
  exact (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq] :
      ((Os.map Finset.card : Multiset ℕ).sort (· ≤ ·)).Perm (Os.map Finset.card)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (Multiset.pairwise_sort _ _) hsort

private lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]

private lemma card_fixedPoints_rightTranslation {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (a : Q) :
    Fintype.card (Function.fixedPoints (rightTranslation a)) =
      (Quandle.profile Q hconn).count 1 := by
  rw [← Equiv.Perm.count_one_cycleLengths, rightTranslation_def, ← Quandle.pointCycleLengths_def,
    Quandle.pointCycleLengths_eq_profile hconn a]

private lemma eq_or_eq_of_fixed_of_count_one_eq_two {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q)
    (hcnt : (Quandle.profile Q hconn).count 1 = 2) {a x y z : Q}
    (hxy : x ≠ y) (hx : rightTranslation a x = x) (hy : rightTranslation a y = y)
    (hz : rightTranslation a z = z) : z = x ∨ z = y := by
  have hcard : Fintype.card (Function.fixedPoints (rightTranslation a)) = 2 := by
    rw [card_fixedPoints_rightTranslation hconn a, hcnt]
  let sx : Function.fixedPoints (rightTranslation a) := ⟨x, hx⟩
  let sy : Function.fixedPoints (rightTranslation a) := ⟨y, hy⟩
  have huniv : ({sx, sy} : Finset (Function.fixedPoints (rightTranslation a))) = Finset.univ :=
    Finset.eq_univ_of_card _
      ((Finset.card_pair fun h ↦ hxy (congrArg Subtype.val h)).trans hcard.symm)
  have hmem : (⟨z, hz⟩ : Function.fixedPoints (rightTranslation a)) ∈ ({sx, sy} : Finset _) :=
    huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.imp (congrArg Subtype.val) (congrArg Subtype.val)

private lemma count_one_and_two_of_case1 {L : List ℕ} (hlen : L.length = 5)
    (h0 : L[0]'(lt5 hlen) = 1) (h1 : L[1]'(lt5 hlen) = 1)
    (h12 : 1 < L[2]'(lt5 hlen)) (h23 : L[2]'(lt5 hlen) < L[3]'(lt5 hlen))
    (h34 : L[3]'(lt5 hlen) < L[4]'(lt5 hlen)) : L.count 1 = 2 ∧ L.count 2 ≤ 1 := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h12 h23 h34
  subst h0; subst h1
  refine ⟨by simp [show c ≠ 1 by omega, show d ≠ 1 by omega, show e ≠ 1 by omega], ?_⟩
  by_cases hc : c = 2 <;> simp [hc, show d ≠ 2 by omega, show e ≠ 2 by omega]

private lemma case1_not_dvd_of_ne {L : List ℕ} (hlen : L.length = 5)
    (h12 : 1 < L[2]'(lt5 hlen)) (h23 : L[2]'(lt5 hlen) < L[3]'(lt5 hlen))
    (h34 : L[3]'(lt5 hlen) < L[4]'(lt5 hlen))
    (hnd23 : ¬ L[2]'(lt5 hlen) ∣ L[3]'(lt5 hlen))
    (hnd24 : ¬ L[2]'(lt5 hlen) ∣ L[4]'(lt5 hlen))
    (hnd34 : ¬ L[3]'(lt5 hlen) ∣ L[4]'(lt5 hlen))
    {t u : Fin L.length} (ht : 2 ≤ t.1) (hu : 2 ≤ u.1) (htu : t ≠ u) : ¬ L[t] ∣ L[u] := by
  have ht_lt : t.1 < 5 := hlen ▸ t.2; have hu_lt : u.1 < 5 := hlen ▸ u.2
  have hne : t.1 ≠ u.1 := Fin.val_ne_of_ne htu
  rcases (by omega : t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4) with ht2 | ht3 | ht4 <;>
    rcases (by omega : u.1 = 2 ∨ u.1 = 3 ∨ u.1 = 4) with hu2 | hu3 | hu4
  · exact absurd (ht2.trans hu2.symm) hne
  · simpa [ht2, hu3] using hnd23
  · simpa [ht2, hu4] using hnd24
  · intro h; have h' : L[3]'(lt5 hlen) ∣ L[2]'(lt5 hlen) := by simpa [ht3, hu2] using h
    have := Nat.le_of_dvd (by omega) h'; omega
  · exact absurd (ht3.trans hu3.symm) hne
  · simpa [ht3, hu4] using hnd34
  · intro h; have h' : L[4]'(lt5 hlen) ∣ L[2]'(lt5 hlen) := by simpa [ht4, hu2] using h
    have := Nat.le_of_dvd (by omega) h'; omega
  · intro h; have h' : L[4]'(lt5 hlen) ∣ L[3]'(lt5 hlen) := by simpa [ht4, hu3] using h
    have := Nat.le_of_dvd (by omega) h'; omega
  · exact absurd (ht4.trans hu4.symm) hne

private lemma case1_c1_props {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(lt5 hlen) = 1) :
    d.cycleSet ⟨1, lt5 hlen⟩ = {d.rep ⟨1, lt5 hlen⟩} ∧ d.base ≠ d.rep ⟨1, lt5 hlen⟩ ∧
    rightTranslation d.base (d.rep ⟨1, lt5 hlen⟩) = d.rep ⟨1, lt5 hlen⟩ := by
  let c0 : Fin (Quandle.profile Q hconn).length := ⟨0, lt5 hlen⟩
  let c1 : Fin (Quandle.profile Q hconn).length := ⟨1, lt5 hlen⟩
  have hsing : d.cycleSet c1 = {d.rep c1} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨d.rep_mem_cycleSet c1, fun x hx ↦ Finset.card_le_one.mp
      (by rw [d.card_cycleSet c1]; exact le_of_eq h01) x hx (d.rep c1) (d.rep_mem_cycleSet c1)⟩
  have hne : d.base ≠ d.rep c1 := fun h ↦ Finset.disjoint_left.mp
    (d.disjoint_cycleSet (s := c0) (t := c1) (Fin.ne_of_val_ne (by simp [c0, c1])))
    d.base_mem_cycleSet_zero (h ▸ d.rep_mem_cycleSet c1)
  have hfix : rightTranslation d.base (d.rep c1) = d.rep c1 := by
    have hm := d.pow_base_mem_cycleSet (d.rep_mem_cycleSet c1) 1
    rw [hsing, Finset.mem_singleton] at hm; simpa using hm
  exact ⟨hsing, hne, hfix⟩

private lemma case1_preimage_mem_cycleSet {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (hc1_sing : d.cycleSet ⟨1, lt5 hlen⟩ = {d.rep ⟨1, lt5 hlen⟩})
    {i : Fin (Quandle.profile Q hconn).length} {x y : Q}
    (hxy : rightTranslation (d.rep i) x = y)
    (h0 : rightTranslation (d.rep i) d.base ≠ y)
    (h1 : rightTranslation (d.rep i) (d.rep ⟨1, lt5 hlen⟩) ≠ y)
    (hoff : ∀ s : Fin (Quandle.profile Q hconn).length, 2 ≤ s.1 → s ≠ i →
      ∀ z ∈ d.cycleSet s, rightTranslation (d.rep i) z ≠ y) : x ∈ d.cycleSet i := by
  obtain ⟨s, hs, _⟩ := d.existsUnique_mem_cycleSet x; have hs_lt : s.1 < 5 := hlen ▸ s.2
  rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ 2 ≤ s.1) with hs0 | hs1 | hs2
  · have hm : x ∈ d.cycleSet ⟨0, lt5 hlen⟩ := (Fin.ext hs0 : s = ⟨0, lt5 hlen⟩) ▸ hs
    rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm; exact absurd (hm ▸ hxy) h0
  · have hm : x ∈ d.cycleSet ⟨1, lt5 hlen⟩ := (Fin.ext hs1 : s = ⟨1, lt5 hlen⟩) ▸ hs
    rw [hc1_sing, Finset.mem_singleton] at hm; exact absurd (hm ▸ hxy) h1
  · by_cases hsi : s = i
    · exact hsi ▸ hs
    · exact False.elim (hoff s hs2 hsi x hs hxy)

end Helpers

/-! ### Case 1: `1 = ℓ₁ = ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅` -/

section Case1Proof

private lemma case1_offdiag_prodSet {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(lt5 hlen) = 1)
    (h12 : 1 < (Quandle.profile Q hconn)[2]'(lt5 hlen))
    (h23 : (Quandle.profile Q hconn)[2]'(lt5 hlen) < (Quandle.profile Q hconn)[3]'(lt5 hlen))
    (h34 : (Quandle.profile Q hconn)[3]'(lt5 hlen) < (Quandle.profile Q hconn)[4]'(lt5 hlen))
    (hnd23 : ¬ (Quandle.profile Q hconn)[2]'(lt5 hlen) ∣ (Quandle.profile Q hconn)[3]'(lt5 hlen))
    (hnd24 : ¬ (Quandle.profile Q hconn)[2]'(lt5 hlen) ∣ (Quandle.profile Q hconn)[4]'(lt5 hlen))
    (hnd34 : ¬ (Quandle.profile Q hconn)[3]'(lt5 hlen) ∣ (Quandle.profile Q hconn)[4]'(lt5 hlen))
    {t u : Fin (Quandle.profile Q hconn).length} (ht : 2 ≤ t.1) (hu : 2 ≤ u.1) (htu : t ≠ u) :
    d.prodSet t u ⊆
      d.cycleUnion (({⟨2, lt5 hlen⟩, ⟨3, lt5 hlen⟩, ⟨4, lt5 hlen⟩} :
        Finset (Fin (Quandle.profile Q hconn).length)).erase u) := by
  intro z hz
  have hL0 : (Quandle.profile Q hconn)[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
  obtain ⟨w, hw_mem, hw⟩ := d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_not_dvd
    (case1_not_dvd_of_ne hlen h12 h23 h34 hnd23 hnd24 hnd34 ht hu htu) hz)
  rw [Finset.mem_filter] at hw_mem
  have hwnd : ¬ (Quandle.profile Q hconn)[w] ∣ (Quandle.profile Q hconn)[u] := hw_mem.2.1
  have hwu : w ≠ u := fun h ↦ hwnd (h ▸ dvd_rfl); have hw5 : w.1 < 5 := hlen ▸ w.2
  rw [CycleDecomposition.mem_cycleUnion_iff]; refine ⟨w, Finset.mem_erase.mpr ⟨hwu, ?_⟩, hw⟩
  rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with h | h | h | h | h
  · exact False.elim (hwnd (by simp [h, hL0]))
  · exact False.elim (hwnd (by simp [h, h01]))
  all_goals simp [Fin.ext_iff, h]

private lemma case1_offdiag_not_01 {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(lt5 hlen) = 1)
    (h12 : 1 < (Quandle.profile Q hconn)[2]'(lt5 hlen))
    (h23 : (Quandle.profile Q hconn)[2]'(lt5 hlen) < (Quandle.profile Q hconn)[3]'(lt5 hlen))
    (h34 : (Quandle.profile Q hconn)[3]'(lt5 hlen) < (Quandle.profile Q hconn)[4]'(lt5 hlen))
    (hnd23 : ¬ (Quandle.profile Q hconn)[2]'(lt5 hlen) ∣ (Quandle.profile Q hconn)[3]'(lt5 hlen))
    (hnd24 : ¬ (Quandle.profile Q hconn)[2]'(lt5 hlen) ∣ (Quandle.profile Q hconn)[4]'(lt5 hlen))
    (hnd34 : ¬ (Quandle.profile Q hconn)[3]'(lt5 hlen) ∣ (Quandle.profile Q hconn)[4]'(lt5 hlen))
    {i s : Fin (Quandle.profile Q hconn).length} (hi2 : 2 ≤ i.1) (hs2 : 2 ≤ s.1) (hsi : s ≠ i)
    {z : Q} (hz : z ∈ d.cycleSet s) :
    rightTranslation (d.rep i) z ≠ d.base ∧ rightTranslation (d.rep i) z ≠ d.rep ⟨1, lt5 hlen⟩ := by
  obtain ⟨u, hu_mem, hu⟩ := d.mem_cycleUnion_iff.mp
    (case1_offdiag_prodSet d hlen h01 h12 h23 h34 hnd23 hnd24 hnd34 hs2 hi2 hsi
      (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep i, d.rep_mem_cycleSet i, rfl⟩))
  have hu3 := (Finset.mem_erase.mp hu_mem).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
  change rightTranslation (d.rep i) z ∈ d.cycleSet u at hu
  have hne : ∀ m ∈ ({0, 1} : Finset ℕ), ∀ hm : m < 5, u ≠ ⟨m, lt5 hlen hm⟩ := fun m hm _ ↦ by
    rcases hu3 with rfl | rfl | rfl <;> exact Fin.ne_of_val_ne (by simp at hm ⊢; omega)
  exact ⟨fun h ↦ Finset.disjoint_left.mp (d.disjoint_cycleSet (hne 0 (by simp) (by decide)))
      (h ▸ hu) d.base_mem_cycleSet_zero,
    fun h ↦ Finset.disjoint_left.mp (d.disjoint_cycleSet (hne 1 (by simp) (by decide)))
      (h ▸ hu) (d.rep_mem_cycleSet _)⟩

/-- **Claim (`\label{ClaimCase1Table}`, Table 4)**: under Case 1
(`1 = ℓ₁ = ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`) with `ℓ₃ ∤ ℓ₄`, `ℓ₃ ∤ ℓ₅`, `ℓ₄ ∤ ℓ₅`, every product set `ℛ_{t, u}`
satisfies the inclusions of Table 4. -/
theorem case1_cycleQuandleTable {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(by omega) = 1)
    (h12 : 1 < (Quandle.profile Q hconn)[2]'(by omega))
    (h23 : (Quandle.profile Q hconn)[2]'(by omega) < (Quandle.profile Q hconn)[3]'(by omega))
    (h34 : (Quandle.profile Q hconn)[3]'(by omega) < (Quandle.profile Q hconn)[4]'(by omega))
    (hnd23 : ¬ (Quandle.profile Q hconn)[2]'(by omega) ∣ (Quandle.profile Q hconn)[3]'(by omega))
    (hnd24 : ¬ (Quandle.profile Q hconn)[2]'(by omega) ∣ (Quandle.profile Q hconn)[4]'(by omega))
    (hnd34 : ¬ (Quandle.profile Q hconn)[3]'(by omega) ∣ (Quandle.profile Q hconn)[4]'(by omega)) :
    let c0 : Fin (Quandle.profile Q hconn).length := ⟨0, by omega⟩
    let c1 : Fin (Quandle.profile Q hconn).length := ⟨1, by omega⟩
    let c2 : Fin (Quandle.profile Q hconn).length := ⟨2, by omega⟩
    let c3 : Fin (Quandle.profile Q hconn).length := ⟨3, by omega⟩
    let c4 : Fin (Quandle.profile Q hconn).length := ⟨4, by omega⟩
    (∀ i : Fin (Quandle.profile Q hconn).length, d.prodSet i c0 ⊆ d.cycleSet i) ∧
    (∀ i : Fin (Quandle.profile Q hconn).length, d.prodSet i c1 ⊆ d.cycleSet i) ∧
    (∀ i ∈ ({c2, c3, c4} : Finset _), d.prodSet i i ⊆ d.cycleUnion {c0, c1, i}) ∧
    (d.prodSet c2 c4 ⊆ d.cycleUnion {c2, c3} ∧ d.prodSet c3 c4 ⊆ d.cycleUnion {c2, c3}) ∧
    (d.prodSet c2 c3 ⊆ d.cycleUnion {c2, c4} ∧ d.prodSet c4 c3 ⊆ d.cycleUnion {c2, c4}) ∧
    (d.prodSet c3 c2 ⊆ d.cycleUnion {c3, c4} ∧ d.prodSet c4 c2 ⊆ d.cycleUnion {c3, c4}) ∧
    (∀ i ∈ ({c2, c3, c4} : Finset _), d.prodSet c0 i ⊆ d.cycleUnion {c1, i}) ∧
    (∀ i ∈ ({c2, c3, c4} : Finset _), d.prodSet c1 i ⊆ d.cycleUnion {c0, i}) := by
  set p := Quandle.profile Q hconn
  have hL0 : p[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
  let c0 : Fin p.length := ⟨0, lt5 hlen⟩; let c1 : Fin p.length := ⟨1, lt5 hlen⟩
  let c2 : Fin p.length := ⟨2, lt5 hlen⟩; let c3 : Fin p.length := ⟨3, lt5 hlen⟩
  let c4 : Fin p.length := ⟨4, lt5 hlen⟩
  have hcnt : p.count 1 = 2 := (count_one_and_two_of_case1 hlen hL0 h01 h12 h23 h34).1
  obtain ⟨hc1_sing, hbase_ne_e2, hR1_e2⟩ := case1_c1_props d hlen h01
  let e2 : Q := d.rep c1; have he2_mem : e2 ∈ d.cycleSet c1 := d.rep_mem_cycleSet c1
  have hdiv_ge2 : ∀ {w i : Fin p.length}, 2 ≤ i.1 → p[w] ∣ p[i] → w = c0 ∨ w = c1 ∨ w = i := by
    intro w i hi2 hwdvd; have hw_lt : w.1 < 5 := hlen ▸ w.2
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ 2 ≤ w.1) with h0 | h1 | h2
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Or.inl (Fin.ext h1))
    · by_cases hwi : w = i
      · exact Or.inr (Or.inr hwi)
      · exact False.elim
          (case1_not_dvd_of_ne hlen h12 h23 h34 hnd23 hnd24 hnd34 h2 hi2 hwi hwdvd)
  have hcol0 : ∀ i : Fin p.length, d.prodSet i c0 ⊆ d.cycleSet i := by
    intro i z hz; obtain ⟨x, hx, y, hy, rfl⟩ := d.mem_prodSet_iff.mp hz
    rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hy; subst hy
    simpa [rightTranslation_apply] using d.pow_base_mem_cycleSet hx 1
  have hbase_e2 : rightTranslation e2 d.base = d.base := by
    obtain ⟨w, hw_mem, hw⟩ := d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_dvd_lcm c0 c1
      (d.mem_prodSet_iff.mpr ⟨d.base, d.base_mem_cycleSet_zero, e2, he2_mem, rfl⟩))
    rw [Finset.mem_filter] at hw_mem
    have hw1 : p[w] = 1 := Nat.eq_one_of_dvd_one (by
      have h := hw_mem.2; change p[w] ∣ Nat.lcm (p[0]'(lt5 hlen)) (p[1]'(lt5 hlen)) at h
      rwa [hL0, h01, Nat.lcm_one_left] at h)
    have hw_lt : w.1 < 5 := hlen ▸ w.2
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with h | h | h | h | h
    · have hm : rightOp d.base e2 ∈ d.cycleSet c0 := (Fin.ext h : w = c0) ▸ hw
      rwa [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm
    · have hm : rightOp d.base e2 ∈ d.cycleSet c1 := (Fin.ext h : w = c1) ▸ hw
      rw [hc1_sing, Finset.mem_singleton] at hm
      exact absurd ((rightTranslation e2).injective (hm.trans (rightOp_self e2).symm)) hbase_ne_e2
    all_goals (exfalso; have : p[w.1]'w.2 = 1 := hw1; simp only [p, h] at this; omega)
  have hcol1 : ∀ i : Fin p.length, d.prodSet i c1 ⊆ d.cycleSet i := by
    intro i z hz; obtain ⟨x, hx, y, hy, rfl⟩ := d.mem_prodSet_iff.mp hz
    rw [hc1_sing, Finset.mem_singleton] at hy; subst hy; have hi_lt : i.1 < 5 := hlen ▸ i.2
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 2 ≤ i.1) with hi0 | hi1 | hi2
    · have : i = c0 := Fin.ext hi0; subst this
      rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hx ⊢; exact hx ▸ hbase_e2
    · have : i = c1 := Fin.ext hi1; subst this
      rw [hc1_sing, Finset.mem_singleton] at hx ⊢; rw [hx]; exact rightOp_self e2
    · obtain ⟨w, hw_mem, hw⟩ := d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_dvd_lcm i c1
        (d.mem_prodSet_iff.mpr ⟨x, hx, e2, he2_mem, rfl⟩))
      rw [Finset.mem_filter] at hw_mem
      have hwdvd : p[w] ∣ p[i] := by
        have h := hw_mem.2; have h1 : p[c1] = 1 := h01; rwa [h1, Nat.lcm_one_right] at h
      rcases hdiv_ge2 hi2 hwdvd with hw0 | hw1 | hwi
      · rw [hw0, d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hw
        exact absurd (((rightTranslation e2).injective (hw.trans hbase_e2.symm)) ▸ hx)
          (Finset.disjoint_left.mp (d.disjoint_cycleSet (Fin.ne_of_val_ne (by simp; omega)))
            d.base_mem_cycleSet_zero)
      · rw [hw1, hc1_sing, Finset.mem_singleton] at hw
        exact absurd (((rightTranslation e2).injective (hw.trans (rightOp_self e2).symm)) ▸ hx)
          (Finset.disjoint_left.mp (d.disjoint_cycleSet (Fin.ne_of_val_ne (by simp [c1]; omega)))
            he2_mem)
      · exact hwi ▸ hw
  have hhi2 : ∀ i ∈ ({c2, c3, c4} : Finset _), 2 ≤ i.1 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [c2, c3, c4]
  have hdiag : ∀ i ∈ ({c2, c3, c4} : Finset _), d.prodSet i i ⊆ d.cycleUnion {c0, c1, i} := by
    intro i hi z hz
    obtain ⟨w, hw_mem, hw⟩ := d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_dvd_lcm i i hz)
    rw [Finset.mem_filter] at hw_mem
    rcases hdiv_ge2 (hhi2 i hi) (by simpa using hw_mem.2) with hw0 | hw1 | hwi
    · exact d.mem_cycleUnion_iff.mpr ⟨c0, by simp, hw0 ▸ hw⟩
    · exact d.mem_cycleUnion_iff.mpr ⟨c1, by simp, hw1 ▸ hw⟩
    · exact d.mem_cycleUnion_iff.mpr ⟨i, by simp, hwi ▸ hw⟩
  have hoffdiag := fun t u ht hu htu ↦
    case1_offdiag_prodSet d hlen h01 h12 h23 h34 hnd23 hnd24 hnd34 (t := t) (u := u) ht hu htu
  have hoff_not_01 := fun i s hi2 hs2 hsi z hz ↦
    case1_offdiag_not_01 d hlen h01 h12 h23 h34 hnd23 hnd24 hnd34 (i := i) (s := s) hi2 hs2 hsi
      (z := z) hz
  have hrow0 : ∀ i ∈ ({c2, c3, c4} : Finset _), d.prodSet c0 i ⊆ d.cycleUnion {c1, i} := by
    intro i hi; have hi2 := hhi2 i hi
    have hLi_ge2 : 2 ≤ p[i] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · change 2 ≤ p[2]'(lt5 hlen); dsimp only [p]; omega
      · change 2 ≤ p[3]'(lt5 hlen); dsimp only [p]; omega
      · change 2 ≤ p[4]'(lt5 hlen); dsimp only [p]; omega
    obtain ⟨v, hvdvd, hvsub, _⟩ :=
      d.prodSet_subset_singleton_cycleSet (u := i) d.cycleSet_zero_eq_singleton
    rcases hdiv_ge2 hi2 hvdvd with hv0 | hv1 | hvi
    · exfalso; rw [hv0] at hvsub
      have hfix_base : rightTranslation (d.rep i) d.base = d.base := by
        have hm := hvsub (d.mem_prodSet_iff.mpr
          ⟨d.base, d.base_mem_cycleSet_zero, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
        rwa [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm
      have hbase_ne_ai : d.base ≠ d.rep i := fun h ↦ Finset.disjoint_left.mp
        (d.disjoint_cycleSet (Fin.ne_of_val_ne (by simp; omega)))
        d.base_mem_cycleSet_zero (h ▸ d.rep_mem_cycleSet i)
      have he2_ne_ai : e2 ≠ d.rep i := fun h ↦ Finset.disjoint_left.mp
        (d.disjoint_cycleSet (Fin.ne_of_val_ne (by simp [c1]; omega)))
        he2_mem (h ▸ d.rep_mem_cycleSet i)
      have he2_not_fix : rightTranslation (d.rep i) e2 ≠ e2 := fun hfix ↦ by
        rcases eq_or_eq_of_fixed_of_count_one_eq_two hconn hcnt hbase_ne_ai hfix_base
          (Quandle.rightTrans_self (d.rep i)) hfix with h | h
        · exact hbase_ne_e2 h.symm
        · exact he2_ne_ai h
      set w : Q := (rightTranslation (d.rep i))⁻¹ e2
      have hw_eq : rightTranslation (d.rep i) w = e2 := perm_apply_inv _ _
      have hw_in_i : w ∈ d.cycleSet i :=
        case1_preimage_mem_cycleSet d hlen hc1_sing hw_eq (hfix_base.symm ▸ hbase_ne_e2)
          he2_not_fix (fun s hs hsi z hz ↦ (hoff_not_01 i s hi2 hs hsi z hz).2)
      have hstep : rightTranslation (d.rep i) (rightTranslation d.base w) =
          rightTranslation (d.rep i) w := by
        calc rightTranslation (d.rep i) (rightTranslation d.base w)
            = (rightTranslation (d.rep i) * rightTranslation d.base) w := rfl
          _ = (rightTranslation d.base * rightTranslation (d.rep i)) w := by
              rw [← CycleDecomposition.perm_four hfix_base]
          _ = rightTranslation (d.rep i) w := by rw [Equiv.Perm.mul_apply, hw_eq, hR1_e2]
      exact d.base_rightTrans_ne_of_mem_cycleSet hw_in_i hLi_ge2
        ((rightTranslation (d.rep i)).injective hstep)
    · exact fun z hz ↦ d.mem_cycleUnion_iff.mpr ⟨c1, by simp, hv1 ▸ hvsub hz⟩
    · exact fun z hz ↦ d.mem_cycleUnion_iff.mpr ⟨i, by simp, hvi ▸ hvsub hz⟩
  have hrow1 : ∀ i ∈ ({c2, c3, c4} : Finset _), d.prodSet c1 i ⊆ d.cycleUnion {c0, i} := by
    intro i hi; have hi2 := hhi2 i hi
    obtain ⟨v, hvdvd, hvsub, _⟩ := d.prodSet_subset_singleton_cycleSet (u := i) hc1_sing
    rcases hdiv_ge2 hi2 hvdvd with hv0 | hv1 | hvi
    · exact fun z hz ↦ d.mem_cycleUnion_iff.mpr ⟨c0, by simp, hv0 ▸ hvsub hz⟩
    · exfalso; rw [hv1] at hvsub
      have hfix_e2 : rightTranslation (d.rep i) e2 = e2 := by
        have hm := hvsub (d.mem_prodSet_iff.mpr ⟨e2, he2_mem, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
        rwa [hc1_sing, Finset.mem_singleton] at hm
      have hc0_ne : c0 ≠ i := Fin.ne_of_val_ne (by simp [c0]; omega)
      have hc1_ne : c1 ≠ i := Fin.ne_of_val_ne (by simp [c1]; omega)
      have he2_ne_ai : e2 ≠ d.rep i := fun h ↦
        Finset.disjoint_left.mp (d.disjoint_cycleSet hc1_ne) he2_mem (h ▸ d.rep_mem_cycleSet i)
      have hbase_ne_ai : d.base ≠ d.rep i := fun h ↦ Finset.disjoint_left.mp
        (d.disjoint_cycleSet hc0_ne) d.base_mem_cycleSet_zero (h ▸ d.rep_mem_cycleSet i)
      have hbase_not_fix : rightTranslation (d.rep i) d.base ≠ d.base := fun hfix ↦ by
        rcases eq_or_eq_of_fixed_of_count_one_eq_two hconn hcnt he2_ne_ai hfix_e2
          (Quandle.rightTrans_self (d.rep i)) hfix with h | h
        · exact hbase_ne_e2 h
        · exact hbase_ne_ai h
      set x : Q := (rightTranslation (d.rep i))⁻¹ d.base
      have hx_eq : rightTranslation (d.rep i) x = d.base := perm_apply_inv _ _
      have hx_in_i : x ∈ d.cycleSet i :=
        case1_preimage_mem_cycleSet d hlen hc1_sing hx_eq hbase_not_fix
          (hfix_e2.symm ▸ hbase_ne_e2.symm)
          (fun s hs hsi z hz ↦ (hoff_not_01 i s hi2 hs hsi z hz).1)
      have hstep : rightTranslation (d.rep i) (rightTranslation e2 x) =
          rightTranslation (d.rep i) x := by
        calc rightTranslation (d.rep i) (rightTranslation e2 x)
            = (rightTranslation (d.rep i) * rightTranslation e2) x := rfl
          _ = (rightTranslation e2 * rightTranslation (d.rep i)) x := by
              rw [← CycleDecomposition.perm_four hfix_e2]
          _ = rightTranslation (d.rep i) x := by rw [Equiv.Perm.mul_apply, hx_eq, hbase_e2]
      rcases eq_or_eq_of_fixed_of_count_one_eq_two hconn hcnt hbase_ne_e2 hbase_e2
        (Quandle.rightTrans_self e2) ((rightTranslation (d.rep i)).injective hstep) with hx0 | hx1
      · exact Finset.disjoint_left.mp (d.disjoint_cycleSet hc0_ne)
          d.base_mem_cycleSet_zero (hx0 ▸ hx_in_i)
      · rw [hx1] at hx_in_i
        exact Finset.disjoint_left.mp (d.disjoint_cycleSet hc1_ne) he2_mem hx_in_i
    · exact fun z hz ↦ d.mem_cycleUnion_iff.mpr ⟨i, by simp, hvi ▸ hvsub hz⟩
  have hpair : ∀ (a b c' : Fin p.length), ({c2, c3, c4} : Finset _).erase a = {b, c'} →
      2 ≤ a.1 → 2 ≤ b.1 → 2 ≤ c'.1 → b.1 ≠ a.1 → c'.1 ≠ a.1 →
      d.prodSet b a ⊆ d.cycleUnion {b, c'} ∧ d.prodSet c' a ⊆ d.cycleUnion {b, c'} :=
    fun a b c' h ha hb hc hba hca ↦
      ⟨h ▸ hoffdiag b a hb ha (Fin.ne_of_val_ne hba),
        h ▸ hoffdiag c' a hc ha (Fin.ne_of_val_ne hca)⟩
  refine ⟨hcol0, hcol1, hdiag,
    hpair c4 c2 c3 (by ext x; simp [Fin.ext_iff, c2, c3, c4]; omega)
      (by simp [c4]) (by simp [c2]) (by simp [c3]) (by simp [c2, c4]) (by simp [c3, c4]),
    hpair c3 c2 c4 (by ext x; simp [Fin.ext_iff, c2, c3, c4]; omega)
      (by simp [c3]) (by simp [c2]) (by simp [c4]) (by simp [c2, c3]) (by simp [c4, c3]),
    hpair c2 c3 c4 (by ext x; simp [Fin.ext_iff, c2, c3, c4])
      (by simp [c2]) (by simp [c3]) (by simp [c4]) (by simp [c3, c2]) (by simp [c4, c2]),
    hrow0, hrow1⟩

private lemma case1_length_eq_two_of_swap {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (hcnt1 : (Quandle.profile Q hconn).count 1 = 2)
    (hcnt2 : (Quandle.profile Q hconn).count 2 ≤ 1)
    {i : Fin (Quandle.profile Q hconn).length} (hi : 2 ≤ i.1)
    (hLi_ge2 : 2 ≤ (Quandle.profile Q hconn)[i])
    (hRa1 : rightTranslation (d.rep i) d.base = d.rep ⟨1, lt5 hlen⟩)
    (hRae2 : rightTranslation (d.rep i) (d.rep ⟨1, lt5 hlen⟩) = d.base) :
    (Quandle.profile Q hconn)[i] = 2 := by
  let c0 : Fin (Quandle.profile Q hconn).length := ⟨0, lt5 hlen⟩
  let c1 : Fin (Quandle.profile Q hconn).length := ⟨1, lt5 hlen⟩
  let e2 : Q := d.rep c1; let ai : Q := d.rep i; let σ := rightTranslation ai
  have hbase_ne_e2 : d.base ≠ e2 := fun h ↦ Finset.disjoint_left.mp
    (d.disjoint_cycleSet (s := c0) (t := c1) (Fin.ne_of_val_ne (by simp [c0, c1])))
    d.base_mem_cycleSet_zero (h ▸ (d.rep_mem_cycleSet c1 : e2 ∈ d.cycleSet c1))
  have horb : σ.permOrbit d.base = {d.base, e2} := by
    refine permOrbit_eq_of_closed (by simp) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr hRa1
      · exact Or.inl hRae2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simpa [σ] using hRa1⟩
  have hcard_orb : (σ.permOrbit d.base).card = 2 := by rw [horb, Finset.card_pair hbase_ne_e2]
  have hconj : ∀ x y : Q, σ x = y → σ * rightTranslation x * σ⁻¹ = rightTranslation y := by
    intro x y hxy; have hact := Rack.rightTrans_act ai x
    rw [← rightTranslation_def, ← rightTranslation_def, ← rightTranslation_def] at hact
    have h1 : ai ◃ x = y := hxy; simpa [σ, h1] using hact.symm
  have hcomm_sq : Commute (σ ^ 2) (rightTranslation d.base) := by
    have hconj_sq : σ ^ 2 * rightTranslation d.base * (σ ^ 2)⁻¹ = rightTranslation d.base := by
      calc σ ^ 2 * rightTranslation d.base * (σ ^ 2)⁻¹
          = σ * (σ * rightTranslation d.base * σ⁻¹) * σ⁻¹ := by simp [pow_two, mul_assoc]
        _ = rightTranslation d.base := by rw [hconj _ _ hRa1, hconj _ _ hRae2]
    exact mul_inv_eq_iff_eq_mul.mp hconj_sq
  have hsq_fix_ci : ∀ x ∈ d.cycleSet i, (σ ^ 2) x = x := by
    intro x hx; obtain ⟨k, _, _, rfl⟩ := d.exists_one_le_cycleElem_eq hx
    change (σ ^ 2 * rightTranslation d.base ^ k) ai = (rightTranslation d.base ^ k) ai
    rw [(hcomm_sq.pow_right k).eq, Equiv.Perm.mul_apply,
      show (σ ^ 2) ai = ai by simp [σ, pow_two, Equiv.Perm.mul_apply, rightTranslation_apply]]
  have hfix_ci : ∀ x ∈ d.cycleSet i, σ x = x := by
    intro x hx
    have hdvd2 := (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd σ x 2).mp (hsq_fix_ci x hx)
    have hpos := Finset.card_pos.mpr ⟨x, Equiv.Perm.self_mem_permOrbit σ x⟩
    have hle2 := Nat.le_of_dvd (by decide) hdvd2
    rcases (by omega : (σ.permOrbit x).card = 1 ∨ (σ.permOrbit x).card = 2) with h1 | h2
    · simpa using (Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd σ x 1).mpr (by rw [h1])
    · exfalso
      have hne_orb : σ.permOrbit x ≠ σ.permOrbit d.base := fun heq ↦ by
        have hx_in : x ∈ ({d.base, e2} : Finset Q) :=
          horb ▸ heq ▸ Equiv.Perm.self_mem_permOrbit _ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with rfl | rfl
        · exact Finset.disjoint_left.mp
            (d.disjoint_cycleSet (s := c0) (t := i) (Fin.ne_of_val_ne (by simp [c0]; omega)))
            d.base_mem_cycleSet_zero hx
        · exact Finset.disjoint_left.mp
            (d.disjoint_cycleSet (s := c1) (t := i) (Fin.ne_of_val_ne (by simp [c1]; omega)))
            (d.rep_mem_cycleSet c1) hx
      have hsub : ({σ.permOrbit x, σ.permOrbit d.base} : Finset (Finset Q)) ⊆
          σ.orbitsFinset.filter (fun O ↦ O.card = 2) := fun O hO ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hO; rw [Finset.mem_filter]
        rcases hO with rfl | rfl
        · exact ⟨σ.permOrbit_mem_orbitsFinset x, h2⟩
        · exact ⟨σ.permOrbit_mem_orbitsFinset d.base, hcard_orb⟩
      have hge2 : 2 ≤ (σ.orbitsFinset.filter (fun O ↦ O.card = 2)).card :=
        (Finset.card_pair hne_orb).symm.le.trans (Finset.card_le_card hsub)
      have hcnt_eq : (Quandle.profile Q hconn).count 2 =
          (σ.orbitsFinset.filter (fun O ↦ O.card = 2)).card := by
        rw [← Quandle.pointCycleLengths_eq_profile hconn ai, Quandle.pointCycleLengths_def,
          ← rightTranslation_def, Equiv.Perm.cycleLengths_def, ← Multiset.coe_count,
          Multiset.sort_eq, ← Equiv.Perm.orbitsFinset_card_multiset_eq_parts σ,
          Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
        change (Multiset.filter (fun O : Finset Q ↦ 2 = O.card) σ.orbitsFinset.val).card =
          (Multiset.filter (fun O : Finset Q ↦ O.card = 2) σ.orbitsFinset.val).card
        congr 1; exact Multiset.filter_congr fun O _ ↦ eq_comm
      omega
  have hcard_fix : (Finset.univ.filter (fun x : Q ↦ σ x = x)).card = 2 := by
    rw [← Fintype.card_subtype]; change Fintype.card (Function.fixedPoints σ) = 2
    rw [card_fixedPoints_rightTranslation hconn ai, hcnt1]
  have hle2 : (Quandle.profile Q hconn)[i] ≤ 2 := by
    rw [← d.card_cycleSet i, ← hcard_fix]
    exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfix_ci x hx⟩
  exact le_antisymm hle2 hLi_ge2

private lemma case1_length_eq_four_of_self {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(lt5 hlen) = 1)
    {i : Fin (Quandle.profile Q hconn).length} (hi : 2 ≤ i.1)
    (hLi_ge3 : 3 ≤ (Quandle.profile Q hconn)[i])
    (hcol0 : ∀ s : Fin (Quandle.profile Q hconn).length, d.prodSet s ⟨0, lt5 hlen⟩ ⊆ d.cycleSet s)
    (hcol1 : ∀ s : Fin (Quandle.profile Q hconn).length, d.prodSet s ⟨1, lt5 hlen⟩ ⊆ d.cycleSet s)
    (hdiag : d.prodSet i i ⊆ d.cycleUnion {⟨0, lt5 hlen⟩, ⟨1, lt5 hlen⟩, i})
    (hv0 : d.prodSet ⟨0, lt5 hlen⟩ i ⊆ d.cycleSet i)
    (hv1 : d.prodSet ⟨1, lt5 hlen⟩ i ⊆ d.cycleSet i) : (Quandle.profile Q hconn)[i] = 4 := by
  classical
  let p := Quandle.profile Q hconn
  let c0 : Fin p.length := ⟨0, lt5 hlen⟩; let c1 : Fin p.length := ⟨1, lt5 hlen⟩
  have hL0 : p[c0] = 1 := by
    simpa [p, c0, List.head_eq_getElem] using Quandle.head_profile_eq_one hconn
  have hL1 : p[c1] = 1 := h01
  let U : Subshelf Q :=
    { carrier := (d.cycleUnion {c0, c1, i} : Set Q)
      act_mem' := fun {x y} hx hy ↦ by
        change rightOp y x ∈ d.cycleUnion {c0, c1, i}
        change x ∈ d.cycleUnion {c0, c1, i} at hx; change y ∈ d.cycleUnion {c0, c1, i} at hy
        obtain ⟨t, ht, hxt⟩ := d.mem_cycleUnion_iff.mp hx
        obtain ⟨s, hs, hys⟩ := d.mem_cycleUnion_iff.mp hy
        have hprod : rightOp y x ∈ d.prodSet s t := d.mem_prodSet_iff.mpr ⟨y, hys, x, hxt, rfl⟩
        have hs_mem := hs; simp only [Finset.mem_insert, Finset.mem_singleton] at ht hs
        rcases ht with ht0 | ht1 | hti
        · rw [ht0] at hprod; exact d.mem_cycleUnion_iff.mpr ⟨s, hs_mem, hcol0 s hprod⟩
        · rw [ht1] at hprod; exact d.mem_cycleUnion_iff.mpr ⟨s, hs_mem, hcol1 s hprod⟩
        · rw [hti] at hprod; rcases hs with hs0 | hs1 | hsi
          · rw [hs0] at hprod; exact d.mem_cycleUnion_iff.mpr ⟨i, by simp, hv0 hprod⟩
          · rw [hs1] at hprod; exact d.mem_cycleUnion_iff.mpr ⟨i, by simp, hv1 hprod⟩
          · rw [hsi] at hprod; exact hdiag hprod }
  let Y : Subquandle Q := U.toSubrackOfFinite
  have hmemY : ∀ z : Q, z ∈ Y ↔ z ∈ d.cycleUnion {c0, c1, i} := fun _ ↦
    Subshelf.mem_toSubrackOfFinite U
  let ybase : Y :=
    ⟨d.base, (hmemY _).mpr (d.mem_cycleUnion_iff.mpr ⟨c0, by simp, d.base_mem_cycleSet_zero⟩)⟩
  let yai : Y :=
    ⟨d.rep i, (hmemY _).mpr (d.mem_cycleUnion_iff.mpr ⟨i, by simp, d.rep_mem_cycleSet i⟩)⟩
  have hcoe_zpow : ∀ (k : ℤ) (x : Y),
      ((rightTranslation ybase ^ k) x).1 = (rightTranslation d.base ^ k) x.1 := by
    have hpow : ∀ (σY : Equiv.Perm Y) (σ : Equiv.Perm Q), (∀ y : Y, (σY y).1 = σ y.1) →
        ∀ (n : ℕ) (x : Y), ((σY ^ n) x).1 = (σ ^ n) x.1 := fun σY σ hσ n ↦ by
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro x; rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, hσ, ih]
    intro k x; cases k with
    | ofNat n =>
      simpa using hpow (rightTranslation ybase) (rightTranslation d.base)
        (fun y ↦ Subrack.coe_act Y ybase y) n x
    | negSucc n =>
      simpa [zpow_negSucc, inv_pow] using
        hpow (rightTranslation ybase)⁻¹ (rightTranslation d.base)⁻¹
          (fun y ↦ Subrack.coe_invAct Y ybase y) (n + 1) x
  have hconnY : Rack.IsConnected Y := by
    rw [isConnected_iff_transitive_rightMulGroup (Q := Y)]; refine ⟨⟨ybase⟩, fun u v ↦ ?_⟩
    have htoCi : ∀ w : Y, ∃ g ∈ rightMulGroup Y, (g w).1 ∈ d.cycleSet i := fun w ↦ by
      obtain ⟨s, hs, hws⟩ := d.mem_cycleUnion_iff.mp ((hmemY w.1).mp w.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨rightTranslation yai, rightTranslation_mem_rightMulGroup yai,
          hv0 (d.mem_prodSet_iff.mpr ⟨w.1, hws, d.rep i, d.rep_mem_cycleSet i, rfl⟩)⟩
      · exact ⟨rightTranslation yai, rightTranslation_mem_rightMulGroup yai,
          hv1 (d.mem_prodSet_iff.mpr ⟨w.1, hws, d.rep i, d.rep_mem_cycleSet i, rfl⟩)⟩
      · exact ⟨1, Subgroup.one_mem _, hws⟩
    obtain ⟨g₁, hg₁, hu'⟩ := htoCi u; obtain ⟨g₂, hg₂, hv'⟩ := htoCi v
    obtain ⟨k₁, hk₁⟩ := Equiv.Perm.mem_permOrbit.mp hu'
    obtain ⟨k₂, hk₂⟩ := Equiv.Perm.mem_permOrbit.mp hv'
    let rpow : Equiv.Perm Y := rightTranslation ybase ^ (k₂ - k₁)
    refine ⟨g₂⁻¹ * rpow * g₁, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₂)
      (Subgroup.zpow_mem _ (rightTranslation_mem_rightMulGroup ybase) (k₂ - k₁))) hg₁, ?_⟩
    have hmid : rpow (g₁ u) = g₂ v := Subtype.ext (by
      rw [hcoe_zpow, ← hk₁, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hk₂])
    simp [Equiv.Perm.mul_apply, hmid]
  have hprofY : Quandle.profile Y hconnY = [1, 1, p[i]] := by
    rw [← Quandle.pointCycleLengths_eq_profile hconnY ybase, Quandle.pointCycleLengths_def,
      ← rightTranslation_def]
    set σY : Equiv.Perm Y := rightTranslation ybase
    let B : Fin p.length → Finset Y := fun s ↦ Finset.univ.filter fun y : Y ↦ y.1 ∈ d.cycleSet s
    have hB_card : ∀ s ∈ ({c0, c1, i} : Finset _), (B s).card = p[s] := fun s hs ↦ by
      rw [← d.card_cycleSet s]
      exact Finset.card_bij (fun (y : Y) _ ↦ y.1) (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
          ⟨⟨x, (hmemY x).mpr (d.mem_cycleUnion_iff.mpr ⟨s, hs, hx⟩)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hB_orb : ∀ s ∈ ({c0, c1, i} : Finset _), B s ∈ σY.orbitsFinset := fun s hs ↦ by
      let ys : Y := ⟨d.rep s, (hmemY _).mpr (d.mem_cycleUnion_iff.mpr
        ⟨s, hs, d.rep_mem_cycleSet s⟩)⟩
      refine Equiv.Perm.mem_orbitsFinset.mpr ⟨ys, ?_⟩
      ext y; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_permOrbit,
        CycleDecomposition.mem_cycleSet_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hcoe_zpow k ys]; exact congrArg Subtype.val hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext (by rw [hcoe_zpow k ys]; exact hk)⟩⟩
    have hB_ne : ∀ s t : Fin p.length, s ∈ ({c0, c1, i} : Finset _) → s ≠ t → B s ≠ B t := by
      intro s t hs hst hEq
      have hm : (⟨d.rep s, (hmemY _).mpr (d.mem_cycleUnion_iff.mpr
          ⟨s, hs, d.rep_mem_cycleSet s⟩)⟩ : Y) ∈ B t :=
        hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.rep_mem_cycleSet s⟩
      exact Finset.disjoint_left.mp (d.disjoint_cycleSet hst)
        (d.rep_mem_cycleSet s) (Finset.mem_filter.mp hm).2
    have hcardY : Fintype.card Y = 1 + 1 + p[i] := by
      have hbij : Fintype.card Y = (d.cycleUnion {c0, c1, i}).card := by
        rw [← Finset.card_univ]
        exact Finset.card_bij (fun (y : Y) _ ↦ y.1) (fun y _ ↦ (hmemY y.1).mp y.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (hmemY x).mpr hx⟩, Finset.mem_univ _,
            rfl⟩)
      rw [hbij, d.card_cycleUnion, Finset.sum_insert (by simp [Fin.ext_iff, c0, c1]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff, c1]; omega), Finset.sum_singleton, hL0, hL1]; ring
    have h1_le : 1 ≤ p[i] := le_trans (by decide) hLi_ge3
    have hcl := cycleLengths_eq_of_orbits (σ := σY) [B c0, B c1, B i]
      (by intro O hO; simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
          rcases hO with rfl | rfl | rfl <;> exact hB_orb _ (by simp))
      (by simp [hB_ne c0 c1 (by simp) (Fin.ne_of_val_ne (by simp [c0, c1])),
            hB_ne c0 i (by simp) (Fin.ne_of_val_ne (by simp [c0]; omega)),
            hB_ne c1 i (by simp) (Fin.ne_of_val_ne (by simp [c1]; omega))])
      (by simp [hB_card c0 (by simp), hB_card c1 (by simp), hB_card i (by simp), hL0, hL1,
            hcardY]; ring)
      (by simp only [List.map_cons, List.map_nil, hB_card c0 (by simp), hB_card c1 (by simp),
            hB_card i (by simp), hL0, hL1, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
          exact ⟨⟨le_rfl, h1_le⟩, h1_le, fun _ h ↦ h.elim⟩)
    simpa [hB_card c0 (by simp), hB_card c1 (by simp), hB_card i (by simp), hL0, hL1] using hcl
  exact Quandle.length_eq_four_of_profile_eq_one_one hconnY hprofY hLi_ge3

/-- **Claim (`\label{ClaimCase1Clash}`)**: Table 4 is incompatible with the standing assumptions
of Case 1 (`1 = ℓ₁ = ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅` with `ℓ₃ ∤ ℓ₄`, `ℓ₃ ∤ ℓ₅`, `ℓ₄ ∤ ℓ₅`), because every
`ℓ_i` (`i ∈ {3, 4, 5}`) is forced to belong to `{2, 4}`. -/
theorem case1_table_clash {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(by omega) = 1)
    (h12 : 1 < (Quandle.profile Q hconn)[2]'(by omega))
    (h23 : (Quandle.profile Q hconn)[2]'(by omega) < (Quandle.profile Q hconn)[3]'(by omega))
    (h34 : (Quandle.profile Q hconn)[3]'(by omega) < (Quandle.profile Q hconn)[4]'(by omega))
    (hnd23 : ¬ (Quandle.profile Q hconn)[2]'(by omega) ∣ (Quandle.profile Q hconn)[3]'(by omega))
    (hnd24 : ¬ (Quandle.profile Q hconn)[2]'(by omega) ∣ (Quandle.profile Q hconn)[4]'(by omega))
    (hnd34 : ¬ (Quandle.profile Q hconn)[3]'(by omega) ∣ (Quandle.profile Q hconn)[4]'(by omega)) :
    False := by
  set p := Quandle.profile Q hconn
  obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
  let c0 : Fin p.length := ⟨0, lt5 hlen⟩; let c1 : Fin p.length := ⟨1, lt5 hlen⟩
  let c2 : Fin p.length := ⟨2, lt5 hlen⟩; let c3 : Fin p.length := ⟨3, lt5 hlen⟩
  let c4 : Fin p.length := ⟨4, lt5 hlen⟩
  obtain ⟨hcnt1, hcnt2⟩ :=
    count_one_and_two_of_case1 hlen (profile_zero_eq_one hconn hlen) h01 h12 h23 h34
  obtain ⟨hc1_sing, hbase_ne_e2, hR1_e2⟩ := case1_c1_props d hlen h01
  let e2 : Q := d.rep c1; have he2_mem : e2 ∈ d.cycleSet c1 := d.rep_mem_cycleSet c1
  obtain ⟨hcol0, hcol1, hdiag, _, _, _, hrow0, hrow1⟩ :=
    case1_cycleQuandleTable d hlen h01 h12 h23 h34 hnd23 hnd24 hnd34
  have hbase_e2 : rightTranslation e2 d.base = d.base := by
    have hm := hcol1 c0 (d.mem_prodSet_iff.mpr ⟨d.base, d.base_mem_cycleSet_zero, e2, he2_mem, rfl⟩)
    rwa [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm
  have hR1_conj_e2 : rightTranslation d.base ^ 1 * rightTranslation e2 *
      (rightTranslation d.base ^ 1)⁻¹ = rightTranslation e2 := by
    have hact := Rack.rightTrans_act d.base e2
    rw [← rightTranslation_def, ← rightTranslation_def, ← rightTranslation_def] at hact
    have h1 : d.base ◃ e2 = e2 := hR1_e2; simpa [h1] using hact.symm
  have hce1 : d.cycleElem c1 1 = e2 := by
    change (rightTranslation d.base ^ 1) e2 = e2; simpa using hR1_e2
  have htwo_or_four : ∀ i ∈ ({c2, c3, c4} : Finset _), p[i] = 2 ∨ p[i] = 4 := by
    intro i hi_mem
    have hi2 : 2 ≤ i.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with rfl | rfl | rfl <;> simp [c2, c3, c4]
    have hLi_ge2 : 2 ≤ p[i] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with rfl | rfl | rfl
      · change 2 ≤ p[2]'(lt5 hlen); dsimp only [p]; omega
      · change 2 ≤ p[3]'(lt5 hlen); dsimp only [p]; omega
      · change 2 ≤ p[4]'(lt5 hlen); dsimp only [p]; omega
    have hoff_not_01 := fun s hs hsi x hx ↦
      case1_offdiag_not_01 d hlen h01 h12 h23 h34 hnd23 hnd24 hnd34 (i := i) (s := s) hi2 hs hsi
        (z := x) hx
    have hc0_ne : c0 ≠ i := Fin.ne_of_val_ne (by simp [c0]; omega)
    have hc1_ne : c1 ≠ i := Fin.ne_of_val_ne (by simp [c1]; omega)
    obtain ⟨v0, _, hv0_sub, _⟩ :=
      d.prodSet_subset_singleton_cycleSet (u := i) d.cycleSet_zero_eq_singleton
    obtain ⟨v1, _, hv1_sub, _⟩ := d.prodSet_subset_singleton_cycleSet (u := i) hc1_sing
    have hv0_or : v0 = c1 ∨ v0 = i := by
      have hp := d.mem_prodSet_iff.mpr
        ⟨d.base, d.base_mem_cycleSet_zero, d.rep i, d.rep_mem_cycleSet i, rfl⟩
      obtain ⟨u, hu_mem, hu⟩ := d.mem_cycleUnion_iff.mp (hrow0 i hi_mem hp)
      rw [(d.existsUnique_mem_cycleSet _).unique (hv0_sub hp) hu]; simpa using hu_mem
    have hv1_or : v1 = c0 ∨ v1 = i := by
      have hp := d.mem_prodSet_iff.mpr ⟨e2, he2_mem, d.rep i, d.rep_mem_cycleSet i, rfl⟩
      obtain ⟨u, hu_mem, hu⟩ := d.mem_cycleUnion_iff.mp (hrow1 i hi_mem hp)
      rw [(d.existsUnique_mem_cycleSet _).unique (hv1_sub hp) hu]; simpa using hu_mem
    rcases hv0_or with hv0 | hv0
    · left; rw [hv0] at hv0_sub
      have hRa1 : rightTranslation (d.rep i) d.base = e2 := by
        have hm := hv0_sub (d.mem_prodSet_iff.mpr
          ⟨d.base, d.base_mem_cycleSet_zero, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
        rwa [hc1_sing, Finset.mem_singleton] at hm
      have hv1_eq : v1 = c0 := by
        rcases hv1_or with hv1 | hv1
        · exact hv1
        · exfalso; rw [hv1] at hv1_sub
          have hRae2_i : rightTranslation (d.rep i) e2 ∈ d.cycleSet i :=
            hv1_sub (d.mem_prodSet_iff.mpr ⟨e2, he2_mem, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
          set y : Q := (rightTranslation (d.rep i))⁻¹ d.base
          have hy_eq : rightTranslation (d.rep i) y = d.base := perm_apply_inv _ _
          have hy_in_i : y ∈ d.cycleSet i :=
            case1_preimage_mem_cycleSet d hlen hc1_sing hy_eq (hRa1.symm ▸ hbase_ne_e2.symm)
              (fun h ↦ Finset.disjoint_left.mp (d.disjoint_cycleSet hc0_ne)
                d.base_mem_cycleSet_zero (h ▸ hRae2_i))
              (fun s hs hsi z hz ↦ (hoff_not_01 s hs hsi z hz).1)
          have hp3 := d.perm_three i c1 1 (hRa1.trans hce1.symm); rw [hR1_conj_e2] at hp3
          have heval : rightTranslation (d.rep i) (rightTranslation d.base y) =
              rightTranslation (d.rep i) y := by
            calc rightTranslation (d.rep i) (rightTranslation d.base y)
                = (rightTranslation (d.rep i) * rightTranslation d.base *
                    (rightTranslation (d.rep i))⁻¹) d.base := by simp [y, Equiv.Perm.mul_apply]
              _ = rightTranslation e2 d.base := by rw [← hp3]
              _ = rightTranslation (d.rep i) y := hbase_e2.trans hy_eq.symm
          exact d.base_rightTrans_ne_of_mem_cycleSet hy_in_i hLi_ge2
            ((rightTranslation (d.rep i)).injective heval)
      rw [hv1_eq] at hv1_sub
      have hRae2 : rightTranslation (d.rep i) e2 = d.base := by
        have hm := hv1_sub (d.mem_prodSet_iff.mpr ⟨e2, he2_mem, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
        rwa [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm
      exact case1_length_eq_two_of_swap d hlen hcnt1 hcnt2 hi2 hLi_ge2 hRa1 hRae2
    · rw [hv0] at hv0_sub
      rcases hv1_or with hv1 | hv1
      · exfalso; rw [hv1] at hv1_sub
        have hRae2 : rightTranslation (d.rep i) e2 = d.base := by
          have hm := hv1_sub (d.mem_prodSet_iff.mpr
            ⟨e2, he2_mem, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
          rwa [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm
        have hRa1_i : rightTranslation (d.rep i) d.base ∈ d.cycleSet i :=
          hv0_sub (d.mem_prodSet_iff.mpr
            ⟨d.base, d.base_mem_cycleSet_zero, d.rep i, d.rep_mem_cycleSet i, rfl⟩)
        set z : Q := (rightTranslation (d.rep i))⁻¹ e2
        have hz_eq : rightTranslation (d.rep i) z = e2 := perm_apply_inv _ _
        have hz_in_i : z ∈ d.cycleSet i :=
          case1_preimage_mem_cycleSet d hlen hc1_sing hz_eq
            (fun h ↦ Finset.disjoint_left.mp (d.disjoint_cycleSet hc1_ne) he2_mem (h ▸ hRa1_i))
            (hRae2.symm ▸ hbase_ne_e2) (fun s hs hsi w hw ↦ (hoff_not_01 s hs hsi w hw).2)
        have hp5 := d.perm_five c1 i 1 (by rw [hce1]; exact hRae2); rw [hR1_conj_e2] at hp5
        have hz_fix : rightTranslation e2 z = z := by
          calc rightTranslation e2 z
              = ((rightTranslation (d.rep i))⁻¹ * rightTranslation d.base *
                  rightTranslation (d.rep i)) z := by rw [← hp5]
            _ = (rightTranslation (d.rep i))⁻¹ (rightTranslation d.base e2) := by
                simp [Equiv.Perm.mul_apply, hz_eq]
            _ = z := by rw [hR1_e2]
        rcases eq_or_eq_of_fixed_of_count_one_eq_two hconn hcnt1 hbase_ne_e2 hbase_e2
          (Quandle.rightTrans_self e2) hz_fix with hz0 | hz1
        · exact Finset.disjoint_left.mp (d.disjoint_cycleSet hc0_ne)
            d.base_mem_cycleSet_zero (hz0 ▸ hz_in_i)
        · rw [hz1] at hz_in_i
          exact Finset.disjoint_left.mp (d.disjoint_cycleSet hc1_ne) he2_mem hz_in_i
      · rw [hv1] at hv1_sub
        by_cases h2 : p[i] = 2
        · exact Or.inl h2
        · exact Or.inr (case1_length_eq_four_of_self d hlen h01 hi2
            (by dsimp only [p] at h2 hLi_ge2; omega)
            hcol0 hcol1 (hdiag i hi_mem) hv0_sub hv1_sub)
  have h2 := htwo_or_four c2 (by simp); have h3 := htwo_or_four c3 (by simp)
  have h4 := htwo_or_four c4 (by simp)
  change p[2]'(lt5 hlen) = 2 ∨ p[2]'(lt5 hlen) = 4 at h2
  change p[3]'(lt5 hlen) = 2 ∨ p[3]'(lt5 hlen) = 4 at h3
  change p[4]'(lt5 hlen) = 2 ∨ p[4]'(lt5 hlen) = 4 at h4; dsimp only [p] at h2 h3 h4; omega

/-- **Lemma (`\label{Case1}`)**: every finite connected quandle of profile length `5` with
`1 = ℓ₁ = ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅` satisfies Hayashi's conjecture. -/
theorem isHayashi_of_profile_length_five_case1 {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : (Quandle.profile Q hconn)[1]'(by omega) = 1)
    (h12 : 1 < (Quandle.profile Q hconn)[2]'(by omega))
    (h23 : (Quandle.profile Q hconn)[2]'(by omega) < (Quandle.profile Q hconn)[3]'(by omega))
    (h34 : (Quandle.profile Q hconn)[3]'(by omega) < (Quandle.profile Q hconn)[4]'(by omega)) :
    Quandle.IsHayashi hconn := by
  set p := Quandle.profile Q hconn
  have htoF : p.toFinset = {1, p[2]'(lt5 hlen), p[3]'(lt5 hlen), p[4]'(lt5 hlen)} := by
    have hL0 : p[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
    ext x; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; have hk5 : k < 5 := hlen ▸ hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hL0
      · exact Or.inl h01
      all_goals simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Quandle.one_mem_profile hconn
      all_goals exact List.getElem_mem (lt5 hlen)
  by_cases hdiv : p[2]'(lt5 hlen) ∣ p[3]'(lt5 hlen) ∨ p[2]'(lt5 hlen) ∣ p[4]'(lt5 hlen) ∨
      p[3]'(lt5 hlen) ∣ p[4]'(lt5 hlen)
  · exact isHayashi_of_three_nontrivial_lengths_not_all_nondiv hconn h12 h23 h34 htoF hdiv
  · push Not at hdiv
    exact False.elim (case1_table_clash hconn hlen h01 h12 h23 h34 hdiv.1 hdiv.2.1 hdiv.2.2)

end Case1Proof

/-! ### Case 5: `1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅` -/

section Case5Proof

private lemma case5_sortedLT {L : List ℕ} (hlen : L.length = 5)
    (h01 : L[0]'(lt5 hlen) < L[1]'(lt5 hlen)) (h12 : L[1]'(lt5 hlen) < L[2]'(lt5 hlen))
    (h23 : L[2]'(lt5 hlen) < L[3]'(lt5 hlen)) (h34 : L[3]'(lt5 hlen) < L[4]'(lt5 hlen)) :
    L.SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij; have hi5 : i < 5 := hlen ▸ hi; have hj5 : j < 5 := hlen ▸ hj
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;> omega

private lemma case5_lt_last {L : List ℕ} (hlen : L.length = 5)
    (h12 : L[1]'(lt5 hlen) < L[2]'(lt5 hlen)) (h23 : L[2]'(lt5 hlen) < L[3]'(lt5 hlen))
    (h34 : L[3]'(lt5 hlen) < L[4]'(lt5 hlen)) {t : Fin L.length} (ht1 : 1 ≤ t.1) (ht3 : t.1 ≤ 3) :
    L[t] < L[4]'(lt5 hlen) := by
  rcases (by omega : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3) with h | h | h <;> simp [h] <;> omega

/-- **Case 5, Subcase (i)**: under `1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`, it is impossible that exactly
one of `ℓ₂, ℓ₃, ℓ₄` fails to divide `ℓ₅` (Corollary 2.4 forces `ℛ_{i, 5} ⊆ ∅`). -/
theorem case5_subcase_one_false {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : 1 < (Quandle.profile Q hconn)[1]'(hlen ▸ by decide))
    (h12 : (Quandle.profile Q hconn)[1]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[2]'(hlen ▸ by decide))
    (h23 : (Quandle.profile Q hconn)[2]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[3]'(hlen ▸ by decide))
    (h34 : (Quandle.profile Q hconn)[3]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    {t : Fin (Quandle.profile Q hconn).length} (ht1 : 1 ≤ t.1) (ht3 : t.1 ≤ 3)
    (hnd : ¬ (Quandle.profile Q hconn)[t.1]'t.2 ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ Nat.lt_succ_self 4))
    (hdvd_other : ∀ u : Fin (Quandle.profile Q hconn).length,
      1 ≤ u.1 → u.1 ≤ 3 → u ≠ t →
        (Quandle.profile Q hconn)[u.1]'u.2 ∣
          (Quandle.profile Q hconn)[4]'(hlen ▸ Nat.lt_succ_self 4)) : False := by
  have hL0 : (Quandle.profile Q hconn)[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
  have hlatin := isLatin_of_strictMono_profile hconn
    (case5_sortedLT hlen (by rw [hL0]; exact h01) h12 h23 h34)
  obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
  let c4 : Fin (Quandle.profile Q hconn).length := ⟨4, lt5 hlen⟩
  have hnd4t : ¬ (Quandle.profile Q hconn)[c4.1]'c4.2 ∣ (Quandle.profile Q hconn)[t.1]'t.2 :=
    fun h ↦ absurd (Nat.le_of_dvd (Quandle.pos_of_mem_profile (List.getElem_mem t.2)) h)
      (not_le.mpr (case5_lt_last hlen h12 h23 h34 ht1 ht3))
  obtain ⟨z, hz⟩ := d.prodSet_nonempty t c4
  obtain ⟨w, hw_mem, _⟩ :=
    d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_of_isLatin hlatin hnd hnd4t hz)
  rw [Finset.mem_filter] at hw_mem
  have hw4 : ¬ (Quandle.profile Q hconn)[w.1]'w.2 ∣ (Quandle.profile Q hconn)[c4.1]'c4.2 :=
    hw_mem.2.1
  have hwt : ¬ (Quandle.profile Q hconn)[w.1]'w.2 ∣ (Quandle.profile Q hconn)[t.1]'t.2 :=
    hw_mem.2.2.1
  have hw5 : w.1 < 5 := hlen ▸ w.2
  by_cases hw0 : w.1 = 0
  · rw [show w = ⟨0, lt5 hlen⟩ from Fin.ext hw0] at hw4
    exact hw4 (by change (Quandle.profile Q hconn)[0]'(lt5 hlen) ∣ _; rw [hL0]; exact one_dvd _)
  · by_cases hw4' : w.1 = 4
    · rw [show w = c4 from Fin.ext hw4'] at hw4; exact hw4 dvd_rfl
    · by_cases hwt_eq : w = t
      · exact hwt (hwt_eq ▸ dvd_rfl)
      · exact hw4 (hdvd_other w (Nat.pos_of_ne_zero hw0)
          (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hw5) hw4')) hwt_eq)

/-- **Case 5, Subcase (ii)**: under `1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`, it is impossible that exactly
two of `ℓ₂, ℓ₃, ℓ₄` fail to divide `ℓ₅` (Corollary 2.4 gives `ℛ_{i, 5} ⊆ C_j` with `ℓ_j < ℓ_5`,
contradicting Latinity). -/
theorem case5_subcase_two_false {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : 1 < (Quandle.profile Q hconn)[1]'(hlen ▸ by decide))
    (h12 : (Quandle.profile Q hconn)[1]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[2]'(hlen ▸ by decide))
    (h23 : (Quandle.profile Q hconn)[2]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[3]'(hlen ▸ by decide))
    (h34 : (Quandle.profile Q hconn)[3]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    {t u : Fin (Quandle.profile Q hconn).length}
    (ht1 : 1 ≤ t.1) (ht3 : t.1 ≤ 3) (hu1 : 1 ≤ u.1) (hu3 : u.1 ≤ 3)
    (hndt : ¬ (Quandle.profile Q hconn)[t.1]'t.2 ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ Nat.lt_succ_self 4))
    (hdvd_other : ∀ k : Fin (Quandle.profile Q hconn).length,
      1 ≤ k.1 → k.1 ≤ 3 → k ≠ t → k ≠ u →
        (Quandle.profile Q hconn)[k.1]'k.2 ∣
          (Quandle.profile Q hconn)[4]'(hlen ▸ Nat.lt_succ_self 4)) : False := by
  have hL0 : (Quandle.profile Q hconn)[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
  have hlatin := isLatin_of_strictMono_profile hconn
    (case5_sortedLT hlen (by rw [hL0]; exact h01) h12 h23 h34)
  obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
  let c4 : Fin (Quandle.profile Q hconn).length := ⟨4, lt5 hlen⟩
  have hnd4t : ¬ (Quandle.profile Q hconn)[c4.1]'c4.2 ∣ (Quandle.profile Q hconn)[t.1]'t.2 :=
    fun h ↦ absurd (Nat.le_of_dvd (Quandle.pos_of_mem_profile (List.getElem_mem t.2)) h)
      (not_le.mpr (case5_lt_last hlen h12 h23 h34 ht1 ht3))
  have hsub : d.prodSet t c4 ⊆ d.cycleSet u := by
    intro z hz
    obtain ⟨w, hw_mem, hw⟩ :=
      d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_of_isLatin hlatin hndt hnd4t hz)
    rw [Finset.mem_filter] at hw_mem
    have hw4 : ¬ (Quandle.profile Q hconn)[w.1]'w.2 ∣ (Quandle.profile Q hconn)[c4.1]'c4.2 :=
      hw_mem.2.1
    have hwt : ¬ (Quandle.profile Q hconn)[w.1]'w.2 ∣ (Quandle.profile Q hconn)[t.1]'t.2 :=
      hw_mem.2.2.1
    have hw5 : w.1 < 5 := hlen ▸ w.2
    by_cases hw0 : w.1 = 0
    · rw [show w = ⟨0, lt5 hlen⟩ from Fin.ext hw0] at hw4
      exact False.elim
        (hw4 (by change (Quandle.profile Q hconn)[0]'(lt5 hlen) ∣ _; rw [hL0]; exact one_dvd _))
    · by_cases hw4' : w.1 = 4
      · rw [show w = c4 from Fin.ext hw4'] at hw4; exact False.elim (hw4 dvd_rfl)
      · by_cases hwu : w = u
        · exact hwu ▸ hw
        · by_cases hwt' : w = t
          · exact False.elim (hwt (hwt' ▸ dvd_rfl))
          · exact False.elim (hw4 (hdvd_other w (Nat.pos_of_ne_zero hw0)
              (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hw5) hw4')) hwt' hwu))
  have himg : (d.cycleSet c4).image (leftTranslation (d.rep t)) ⊆ d.cycleSet u := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hsub (d.mem_prodSet_iff.mpr ⟨d.rep t, d.rep_mem_cycleSet t, x, hx, rfl⟩)
  have hcard : (Quandle.profile Q hconn)[c4] ≤ (Quandle.profile Q hconn)[u] := by
    rw [← d.card_cycleSet c4, ← d.card_cycleSet u,
      ← Finset.card_image_of_injective (d.cycleSet c4) (hlatin (d.rep t)).injective]
    exact Finset.card_le_card himg
  exact absurd hcard (not_le.mpr (case5_lt_last hlen h12 h23 h34 hu1 hu3))

/-- **Case 5, Subcase (iii) — Table 8 (`\label{table:8}`)**: under `1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`
with `ℓ₂, ℓ₃, ℓ₄ ∤ ℓ₅`, column `C₅` of the cycle quandle table satisfies `ℛ_{1,5} ⊆ C₅`,
`ℛ_{2,5} ⊆ C_{3,4}`, `ℛ_{3,5} ⊆ C_{2,4}`, `ℛ_{4,5} ⊆ C_{2,3}`, and `ℛ_{5,5} ⊆ C_{1,5}`. -/
theorem case5_subcase_three_table {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : 1 < (Quandle.profile Q hconn)[1]'(hlen ▸ by decide))
    (h12 : (Quandle.profile Q hconn)[1]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[2]'(hlen ▸ by decide))
    (h23 : (Quandle.profile Q hconn)[2]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[3]'(hlen ▸ by decide))
    (h34 : (Quandle.profile Q hconn)[3]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    (hnd14 : ¬ (Quandle.profile Q hconn)[1]'(hlen ▸ by decide) ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    (hnd24 : ¬ (Quandle.profile Q hconn)[2]'(hlen ▸ by decide) ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    (hnd34 : ¬ (Quandle.profile Q hconn)[3]'(hlen ▸ by decide) ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide)) :
    let c0 : Fin (Quandle.profile Q hconn).length := ⟨0, hlen ▸ by decide⟩
    let c1 : Fin (Quandle.profile Q hconn).length := ⟨1, hlen ▸ by decide⟩
    let c2 : Fin (Quandle.profile Q hconn).length := ⟨2, hlen ▸ by decide⟩
    let c3 : Fin (Quandle.profile Q hconn).length := ⟨3, hlen ▸ by decide⟩
    let c4 : Fin (Quandle.profile Q hconn).length := ⟨4, hlen ▸ by decide⟩
    d.prodSet c0 c4 ⊆ d.cycleSet c4 ∧ d.prodSet c1 c4 ⊆ d.cycleUnion {c2, c3} ∧
    d.prodSet c2 c4 ⊆ d.cycleUnion {c1, c3} ∧ d.prodSet c3 c4 ⊆ d.cycleUnion {c1, c2} ∧
    d.prodSet c4 c4 ⊆ d.cycleUnion {c0, c4} := by
  set p := Quandle.profile Q hconn
  have hL0 : p[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
  let c0 : Fin p.length := ⟨0, lt5 hlen⟩; let c1 : Fin p.length := ⟨1, lt5 hlen⟩
  let c2 : Fin p.length := ⟨2, lt5 hlen⟩; let c3 : Fin p.length := ⟨3, lt5 hlen⟩
  let c4 : Fin p.length := ⟨4, lt5 hlen⟩
  have hlatin := isLatin_of_strictMono_profile hconn
    (case5_sortedLT hlen (by rw [hL0]; exact h01) h12 h23 h34)
  have hdvd4 : ∀ w : Fin p.length, p[w] ∣ p[c4] → w = c0 ∨ w = c4 := by
    intro w hw; have hw5 : w.1 < 5 := hlen ▸ w.2
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact False.elim (hnd14 (by simpa [h, c4] using hw))
    · exact False.elim (hnd24 (by simpa [h, c4] using hw))
    · exact False.elim (hnd34 (by simpa [h, c4] using hw))
    · exact Or.inr (Fin.ext h)
  have h04 : d.prodSet c0 c4 ⊆ d.cycleSet c4 := by
    obtain ⟨v, hvdvd, hvsub, _⟩ :=
      d.prodSet_subset_singleton_cycleSet (u := c4) d.cycleSet_zero_eq_singleton
    rcases hdvd4 v hvdvd with rfl | rfl
    · exfalso; have hm := hvsub (d.mem_prodSet_iff.mpr
        ⟨d.base, d.base_mem_cycleSet_zero, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hm
      have heq : d.base = d.rep c4 := (hlatin d.base).injective (by
        change rightOp d.base d.base = rightOp d.base (d.rep c4); rw [rightOp_self]; exact hm.symm)
      exact Finset.disjoint_left.mp
        (d.disjoint_cycleSet (s := c0) (t := c4) (Fin.ne_of_val_ne (by simp [c0, c4])))
        d.base_mem_cycleSet_zero (heq ▸ d.rep_mem_cycleSet c4)
    · exact hvsub
  have hmid : ∀ t : Fin p.length, 1 ≤ t.1 → t.1 ≤ 3 → ¬ p[t] ∣ p[c4] →
      d.prodSet t c4 ⊆ d.cycleUnion (({c1, c2, c3} : Finset _).erase t) := by
    intro t ht1 ht3 hndt z hz
    have hnd4t : ¬ p[c4] ∣ p[t] := fun h ↦
      absurd (Nat.le_of_dvd (Quandle.pos_of_mem_profile (List.getElem_mem t.2)) h)
        (not_le.mpr (case5_lt_last hlen h12 h23 h34 ht1 ht3))
    obtain ⟨w, hw_mem, hw⟩ :=
      d.mem_cycleUnion_iff.mp (d.prodSet_subset_cycleUnion_of_isLatin hlatin hndt hnd4t hz)
    rw [Finset.mem_filter] at hw_mem
    have hw4 : ¬ p[w] ∣ p[c4] := hw_mem.2.1; have hne : w ≠ t := fun h ↦ hw_mem.2.2.1 (h ▸ dvd_rfl)
    have hw5 : w.1 < 5 := hlen ▸ w.2; rw [CycleDecomposition.mem_cycleUnion_iff]
    refine ⟨w, Finset.mem_erase.mpr ⟨hne, ?_⟩, hw⟩
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with h | h | h | h | h
    · exact False.elim (hw4 (by simp [h, hL0]))
    · simp [Fin.ext_iff, c1, h]
    · simp [Fin.ext_iff, c2, h]
    · simp [Fin.ext_iff, c3, h]
    · exact False.elim (hw4 (by simp [c4, h]))
  have h44 : d.prodSet c4 c4 ⊆ d.cycleUnion {c0, c4} := by
    intro z hz; obtain ⟨w, hw_mem, hw⟩ := d.mem_cycleUnion_iff.mp
      (d.prodSet_subset_cycleUnion_dvd_lcm c4 c4 hz)
    rw [Finset.mem_filter] at hw_mem; rw [CycleDecomposition.mem_cycleUnion_iff]
    rcases hdvd4 w (by simpa using hw_mem.2) with rfl | rfl <;> exact ⟨_, by simp, hw⟩
  have he : ∀ (a b c' : Fin p.length), ({c1, c2, c3} : Finset _).erase a = {b, c'} →
      1 ≤ a.1 → a.1 ≤ 3 → ¬ p[a] ∣ p[c4] → d.prodSet a c4 ⊆ d.cycleUnion {b, c'} :=
    fun a _ _ h ha1 ha3 hnd ↦ h ▸ hmid a ha1 ha3 hnd
  refine ⟨h04, he c1 c2 c3 (by ext x; simp [Fin.ext_iff, c1, c2, c3])
      (by simp [c1]) (by simp [c1]) hnd14,
    he c2 c1 c3 (by ext x; simp [Fin.ext_iff, c1, c2, c3]; omega)
      (by simp [c2]) (by simp [c2]) hnd24,
    he c3 c1 c2 (by ext x; simp [Fin.ext_iff, c1, c2, c3]; omega)
      (by simp [c3]) (by simp [c3]) hnd34, h44⟩

/-- **Case 5, Subcase (iii)**: under `1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅`, it is impossible that none of
`ℓ₂, ℓ₃, ℓ₄` divides `ℓ₅` (Theorem 2.2 (3) yields two disjoint images of `C₄` inside `C_{2,3}`,
forcing `2 · ℓ₄ ≤ ℓ₂ + ℓ₃`). -/
theorem case5_subcase_three_false {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : 1 < (Quandle.profile Q hconn)[1]'(hlen ▸ by decide))
    (h12 : (Quandle.profile Q hconn)[1]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[2]'(hlen ▸ by decide))
    (h23 : (Quandle.profile Q hconn)[2]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[3]'(hlen ▸ by decide))
    (h34 : (Quandle.profile Q hconn)[3]'(hlen ▸ by decide) <
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    (hnd14 : ¬ (Quandle.profile Q hconn)[1]'(hlen ▸ by decide) ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    (hnd24 : ¬ (Quandle.profile Q hconn)[2]'(hlen ▸ by decide) ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide))
    (hnd34 : ¬ (Quandle.profile Q hconn)[3]'(hlen ▸ by decide) ∣
      (Quandle.profile Q hconn)[4]'(hlen ▸ by decide)) : False := by
  set p := Quandle.profile Q hconn
  obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
  let c0 : Fin p.length := ⟨0, lt5 hlen⟩; let c1 : Fin p.length := ⟨1, lt5 hlen⟩
  let c2 : Fin p.length := ⟨2, lt5 hlen⟩; let c3 : Fin p.length := ⟨3, lt5 hlen⟩
  let c4 : Fin p.length := ⟨4, lt5 hlen⟩
  obtain ⟨h04, _, _, h34_tab, h44⟩ :=
    case5_subcase_three_table d hlen h01 h12 h23 h34 hnd14 hnd24 hnd34
  let r5 : Equiv.Perm Q := rightTranslation (d.rep c4)
  let τ : Equiv.Perm Q := r5 * rightTranslation d.base * r5⁻¹
  have hr5_base : r5 d.base ∈ d.cycleSet c4 := h04 (d.mem_prodSet_iff.mpr
    ⟨d.base, d.base_mem_cycleSet_zero, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
  obtain ⟨k, _, _, hk⟩ := d.exists_one_le_cycleElem_eq hr5_base
  have hp3 := d.perm_three c4 c4 k hk.symm
  have himg1 : (d.cycleSet c3).image r5 ⊆ d.cycleUnion {c1, c2} := by
    intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact h34_tab (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
  have himg2 : (d.cycleSet c3).image τ ⊆ d.cycleUnion {c1, c2} := by
    intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; dsimp only [τ, r5]; rw [← hp3]
    have hz1 : ((rightTranslation d.base ^ k)⁻¹) z ∈ d.cycleSet c3 := by
      simpa [zpow_neg] using d.zpow_base_mem_cycleSet hz (-(k : ℤ))
    obtain ⟨u, hu_mem, hu⟩ := d.mem_cycleUnion_iff.mp
      (h34_tab (d.mem_prodSet_iff.mpr ⟨_, hz1, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩))
    exact d.mem_cycleUnion_iff.mpr ⟨u, hu_mem, d.pow_base_mem_cycleSet hu k⟩
  have h12_ne3 : ∀ u ∈ ({c1, c2} : Finset _), u ≠ c3 := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Fin.ne_of_val_ne (by simp [c1, c3])
    · exact Fin.ne_of_val_ne (by simp [c2, c3])
  have hpre_c3 : ∀ z ∈ d.cycleSet c3, r5⁻¹ z ∈ d.cycleUnion {c1, c2} := by
    intro z hz; obtain ⟨s, hs, _⟩ := d.existsUnique_mem_cycleSet (r5⁻¹ z)
    have hz_eq : r5 (r5⁻¹ z) = z := perm_apply_inv r5 z; have hs5 : s.1 < 5 := hlen ▸ s.2
    rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3 ∨ s.1 = 4) with h | h | h | h | h
    · exfalso; rw [show s = c0 from Fin.ext h] at hs
      have hm : r5 (r5⁻¹ z) ∈ d.cycleSet c4 :=
        h04 (d.mem_prodSet_iff.mpr ⟨r5⁻¹ z, hs, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      exact Finset.disjoint_left.mp
        (d.disjoint_cycleSet (s := c3) (t := c4) (Fin.ne_of_val_ne (by simp [c3, c4])))
        hz (hz_eq ▸ hm)
    · exact d.mem_cycleUnion_iff.mpr ⟨c1, by simp, (Fin.ext h : s = c1) ▸ hs⟩
    · exact d.mem_cycleUnion_iff.mpr ⟨c2, by simp, (Fin.ext h : s = c2) ▸ hs⟩
    · exfalso; rw [show s = c3 from Fin.ext h] at hs
      have hm : r5 (r5⁻¹ z) ∈ d.cycleUnion {c1, c2} :=
        h34_tab (d.mem_prodSet_iff.mpr ⟨r5⁻¹ z, hs, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      rw [hz_eq, CycleDecomposition.mem_cycleUnion_iff] at hm; obtain ⟨u, hu_mem, hu⟩ := hm
      exact Finset.disjoint_left.mp (d.disjoint_cycleSet (h12_ne3 u hu_mem)) hu hz
    · exfalso; rw [show s = c4 from Fin.ext h] at hs
      have hm : r5 (r5⁻¹ z) ∈ d.cycleUnion {c0, c4} :=
        h44 (d.mem_prodSet_iff.mpr ⟨r5⁻¹ z, hs, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      rw [hz_eq, CycleDecomposition.mem_cycleUnion_iff] at hm; obtain ⟨u, hu_mem, hu⟩ := hm
      have hu3 : u ≠ c3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · exact Fin.ne_of_val_ne (by simp [c0, c3])
        · exact Fin.ne_of_val_ne (by simp [c4, c3])
      exact Finset.disjoint_left.mp (d.disjoint_cycleSet hu3) hu hz
  have hdisj : Disjoint ((d.cycleSet c3).image r5) ((d.cycleSet c3).image τ) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp hy2
    obtain ⟨u, hu_mem, hu⟩ := d.mem_cycleUnion_iff.mp (hpre_c3 z₂ hz₂)
    exact Finset.disjoint_left.mp (d.disjoint_cycleSet (h12_ne3 u hu_mem))
      ((r5.injective heq) ▸ by simpa using d.pow_base_mem_cycleSet hu 1) hz₁
  have hcard_le : p[c3] + p[c3] ≤ p[c1] + p[c2] := by
    have hcu_card : (d.cycleUnion {c1, c2}).card = p[c1] + p[c2] := by
      rw [d.card_cycleUnion, Finset.sum_pair (Fin.ne_of_val_ne (by simp [c1, c2]))]
    have hle := Finset.card_le_card (Finset.union_subset himg1 himg2)
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ r5.injective,
      Finset.card_image_of_injective _ τ.injective, d.card_cycleSet c3, hcu_card] at hle
  change p[3]'(lt5 hlen) + p[3]'(lt5 hlen) ≤ p[1]'(lt5 hlen) + p[2]'(lt5 hlen) at hcard_le
  dsimp only [p] at hcard_le; omega

/-- **Lemma (`\label{Case5}`)**: every finite connected quandle of profile length `5` with strictly
increasing profile `1 = ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄ < ℓ₅` satisfies Hayashi's conjecture. -/
theorem isHayashi_of_profile_length_five_case5 {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (h01 : 1 < (Quandle.profile Q hconn)[1]'(by omega))
    (h12 : (Quandle.profile Q hconn)[1]'(by omega) < (Quandle.profile Q hconn)[2]'(by omega))
    (h23 : (Quandle.profile Q hconn)[2]'(by omega) < (Quandle.profile Q hconn)[3]'(by omega))
    (h34 : (Quandle.profile Q hconn)[3]'(by omega) < (Quandle.profile Q hconn)[4]'(by omega)) :
    Quandle.IsHayashi hconn := by
  set p := Quandle.profile Q hconn
  have hsub1 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i ≤ 3),
      ¬ p[i]'(lt5 hlen (by omega)) ∣ p[4]'(lt5 hlen) →
      (i = 1 ∨ p[1]'(lt5 hlen) ∣ p[4]'(lt5 hlen)) → (i = 2 ∨ p[2]'(lt5 hlen) ∣ p[4]'(lt5 hlen)) →
      (i = 3 ∨ p[3]'(lt5 hlen) ∣ p[4]'(lt5 hlen)) → False := fun i hi1 hi3 hnd h1 h2 h3 ↦
    case5_subcase_one_false hconn hlen h01 h12 h23 h34 (t := ⟨i, lt5 hlen (by omega)⟩) hi1 hi3 hnd
      fun u _ _ hne ↦ by
        rcases (by omega : u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3) with hu | hu | hu
        · simpa [hu] using h1.resolve_left fun h ↦ hne (Fin.ext (hu.trans h.symm))
        · simpa [hu] using h2.resolve_left fun h ↦ hne (Fin.ext (hu.trans h.symm))
        · simpa [hu] using h3.resolve_left fun h ↦ hne (Fin.ext (hu.trans h.symm))
  have hsub2 : ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (hj1 : 1 ≤ j) (hj3 : j ≤ 3),
      ¬ p[i]'(lt5 hlen (by omega)) ∣ p[4]'(lt5 hlen) →
      (i = 1 ∨ j = 1 ∨ p[1]'(lt5 hlen) ∣ p[4]'(lt5 hlen)) →
      (i = 2 ∨ j = 2 ∨ p[2]'(lt5 hlen) ∣ p[4]'(lt5 hlen)) →
      (i = 3 ∨ j = 3 ∨ p[3]'(lt5 hlen) ∣ p[4]'(lt5 hlen)) → False :=
    fun i j hi1 hi3 hj1 hj3 hnd h1 h2 h3 ↦
      case5_subcase_two_false hconn hlen h01 h12 h23 h34 (t := ⟨i, lt5 hlen (by omega)⟩)
        (u := ⟨j, lt5 hlen (by omega)⟩) hi1 hi3 hj1 hj3 hnd fun k _ _ hki hkj ↦ by
          have hk5 : k.1 < 5 := hlen ▸ k.2
          have hk' : ∀ (m : ℕ) (hm : k.1 = m),
              (i = m ∨ j = m ∨ p[m]'(lt5 hlen (by omega)) ∣ p[4]'(lt5 hlen)) →
              p[k.1]'k.2 ∣ p[4]'(lt5 hlen) := fun m hm h ↦ by
            simpa [hm] using (h.resolve_left fun h' ↦ hki (Fin.ext (hm.trans h'.symm))).resolve_left
              fun h' ↦ hkj (Fin.ext (hm.trans h'.symm))
          rcases (by omega : k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with hk | hk | hk
          · exact hk' 1 hk h1
          · exact hk' 2 hk h2
          · exact hk' 3 hk h3
  have h14 : p[1]'(lt5 hlen) ∣ p[4]'(lt5 hlen) ∧ p[2]'(lt5 hlen) ∣ p[4]'(lt5 hlen) ∧
      p[3]'(lt5 hlen) ∣ p[4]'(lt5 hlen) := by
    by_cases d1 : p[1]'(lt5 hlen) ∣ p[4]'(lt5 hlen) <;>
      by_cases d2 : p[2]'(lt5 hlen) ∣ p[4]'(lt5 hlen) <;>
      by_cases d3 : p[3]'(lt5 hlen) ∣ p[4]'(lt5 hlen)
    · exact ⟨d1, d2, d3⟩
    · exact False.elim (hsub1 3 (by decide) le_rfl d3 (Or.inr d1) (Or.inr d2) (Or.inl rfl))
    · exact False.elim (hsub1 2 (by decide) (by decide) d2 (Or.inr d1) (Or.inl rfl) (Or.inr d3))
    · exact False.elim (hsub2 2 3 (by decide) (by decide) (by decide) le_rfl d2
        (Or.inr (Or.inr d1)) (Or.inl rfl) (Or.inr (Or.inl rfl)))
    · exact False.elim (hsub1 1 le_rfl (by decide) d1 (Or.inl rfl) (Or.inr d2) (Or.inr d3))
    · exact False.elim (hsub2 1 3 le_rfl (by decide) (by decide) le_rfl d1
        (Or.inl rfl) (Or.inr (Or.inr d2)) (Or.inr (Or.inl rfl)))
    · exact False.elim (hsub2 1 2 le_rfl (by decide) (by decide) (by decide) d1
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr d3)))
    · exact False.elim (case5_subcase_three_false hconn hlen h01 h12 h23 h34 d1 d2 d3)
  rw [Quandle.isHayashi_def]; intro ℓ hℓ
  have hlast : p.getLast (Quandle.profile_ne_nil hconn) = p[4]'(lt5 hlen) := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  rw [hlast]; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hℓ; have hk5 : k < 5 := hlen ▸ hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · have hL0 : p[0]'(lt5 hlen) = 1 := by
      simpa [p, List.head_eq_getElem] using Quandle.head_profile_eq_one hconn
    change p[0]'(lt5 hlen) ∣ _; rw [hL0]; exact one_dvd _
  · exact h14.1
  · exact h14.2.1
  · exact h14.2.2
  · exact dvd_rfl

end Case5Proof

/-! ### Proposition 3.3 (`c = 5`) and Main Theorem (Theorem 1.3) -/

section MainTheorems

private lemma isHayashi_of_profile_length_five_twoEqual {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5)
    (i : ℕ) (hi1 : 1 ≤ i) (hic : i + 1 < 5)
    (heq : (Quandle.profile Q hconn)[i]'(by omega) = (Quandle.profile Q hconn)[i + 1]'(by omega))
    (hlt : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 < k.1 → ¬ (j.1 = i ∧ k.1 = i + 1) →
        (Quandle.profile Q hconn)[j] < (Quandle.profile Q hconn)[k])
    (a b c' : Fin (Quandle.profile Q hconn).length)
    (ha : 1 ≤ a.1 ∧ a.1 ≠ i + 1) (hb : 1 ≤ b.1 ∧ b.1 ≠ i + 1) (hc : 1 ≤ c'.1 ∧ c'.1 ≠ i + 1)
    (hab : a.1 < b.1) (hbc : b.1 < c'.1)
    (hcov : ∀ k : Fin (Quandle.profile Q hconn).length,
      k.1 = 0 ∨ k.1 = i + 1 ∨ k = a ∨ k = b ∨ k = c') : Quandle.IsHayashi hconn := by
  have hL0 : (Quandle.profile Q hconn)[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
  have h1a : 1 < (Quandle.profile Q hconn)[a] := by
    have := hlt ⟨0, lt5 hlen⟩ a (by dsimp; omega) (by dsimp; omega); simpa [hL0] using this
  have hlab := hlt a b hab (by omega); have hlbc := hlt b c' hbc (by omega)
  have htoF : (Quandle.profile Q hconn).toFinset =
      {1, (Quandle.profile Q hconn)[a], (Quandle.profile Q hconn)[b],
        (Quandle.profile Q hconn)[c']} := by
    ext x; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rcases hcov ⟨k, hk⟩ with h0 | hi1' | rfl | rfl | rfl
      · exact Or.inl (by change k = 0 at h0; subst h0; exact hL0)
      · change k = i + 1 at hi1'; subst hi1'
        let f : Fin (Quandle.profile Q hconn).length → ℕ := fun idx ↦ (Quandle.profile Q hconn)[idx]
        rcases hcov ⟨i, by omega⟩ with h | h | h | h | h
        · exfalso; change i = 0 at h; omega
        · exfalso; change i = i + 1 at h; omega
        · exact Or.inr (Or.inl (heq.symm.trans (congrArg f h)))
        · exact Or.inr (Or.inr (Or.inl (heq.symm.trans (congrArg f h))))
        · exact Or.inr (Or.inr (Or.inr (heq.symm.trans (congrArg f h))))
      all_goals simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Quandle.one_mem_profile hconn
      · exact List.getElem_mem a.2
      · exact List.getElem_mem b.2
      · exact List.getElem_mem c'.2
  by_cases hdiv : (Quandle.profile Q hconn)[a] ∣ (Quandle.profile Q hconn)[b] ∨
      (Quandle.profile Q hconn)[a] ∣ (Quandle.profile Q hconn)[c'] ∨
      (Quandle.profile Q hconn)[b] ∣ (Quandle.profile Q hconn)[c']
  · exact isHayashi_of_three_nontrivial_lengths_not_all_nondiv hconn h1a hlab hlbc htoF hdiv
  · push Not at hdiv
    refine False.elim (no_quandle_profile_length_five_with_twoEqual hconn hlen i hi1 hic heq hlt
      fun j k hj0 hji hk0 hki hjk hd ↦ ?_)
    have hmem : ∀ z : Fin (Quandle.profile Q hconn).length,
        z.1 ≠ 0 → z.1 ≠ i + 1 → z = a ∨ z = b ∨ z = c' := fun z hz0 hzi ↦ by
      rcases hcov z with h | h | rfl | rfl | rfl
      · exact absurd h hz0
      · exact absurd h hzi
      all_goals simp
    rcases hmem j hj0 hji with rfl | rfl | rfl <;> rcases hmem k hk0 hki with rfl | rfl | rfl
    all_goals first
      | exact hjk rfl | exact hdiv.1 hd | exact hdiv.2.1 hd | exact hdiv.2.2 hd
      | (have := Nat.le_of_dvd (by omega) hd; omega)

/-- **Proposition 3.3 (`\label{prop:c5}`)**: every finite connected quandle whose profile has
length `5` satisfies Hayashi's conjecture. -/
theorem isHayashi_of_profile_length_five {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length = 5) :
    Quandle.IsHayashi hconn := by
  set p := Quandle.profile Q hconn
  let S : Finset (Fin (p.length - 1)) :=
    Finset.univ.filter fun i ↦ p[i.1]'(by omega) < p[i.1 + 1]'(by omega)
  by_cases hS : S.card ≤ 2
  · exact (summary_small_lt_cases hconn hS).2
  · have hnot2 : ∀ u v : ℕ, (hu : u < p.length - 1) → (hv : v < p.length - 1) → u ≠ v →
        p[u]'(by omega) = p[u + 1]'(by omega) → p[v]'(by omega) = p[v + 1]'(by omega) → False :=
      fun u v hu hv huv hequ heqv ↦ by
        let u' : Fin (p.length - 1) := ⟨u, hu⟩; let v' : Fin (p.length - 1) := ⟨v, hv⟩
        have huS : u' ∉ S := fun h ↦ by
          have hlt := (Finset.mem_filter.mp h).2; dsimp [u'] at hlt; omega
        have hvS : v' ∉ S := fun h ↦ by
          have hlt := (Finset.mem_filter.mp h).2; dsimp [v'] at hlt; omega
        have hsub : S ⊆ (Finset.univ.erase u').erase v' := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hvS (h ▸ hx),
            Finset.mem_erase.mpr ⟨fun h ↦ huS (h ▸ hx), Finset.mem_univ x⟩⟩
        have h1 := Finset.card_erase_add_one
          (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (show v'.1 ≠ u'.1 from huv.symm),
            Finset.mem_univ v'⟩)
        have h2 := Finset.card_erase_add_one (Finset.mem_univ u')
        have h3 : (Finset.univ : Finset (Fin (p.length - 1))).card = 4 := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        have hle := Finset.card_le_card hsub; omega
    have hpair : p.Pairwise (· ≤ ·) := Quandle.pairwise_le_profile hconn
    have hL0 : p[0]'(lt5 hlen) = 1 := profile_zero_eq_one hconn hlen
    have h01 := List.pairwise_iff_getElem.mp hpair 0 1 (lt5 hlen) (lt5 hlen) (by decide)
    have h12 := List.pairwise_iff_getElem.mp hpair 1 2 (lt5 hlen) (lt5 hlen) (by decide)
    have h23 := List.pairwise_iff_getElem.mp hpair 2 3 (lt5 hlen) (lt5 hlen) (by decide)
    have h34 := List.pairwise_iff_getElem.mp hpair 3 4 (lt5 hlen) (lt5 hlen) (by decide)
    have htwo : ∀ (i a b c' : ℕ) (hi1 : 1 ≤ i) (hic : i + 1 < 5)
        (ha5 : a < 5) (hb5 : b < 5) (hc5 : c' < 5),
        (1 ≤ a ∧ a ≠ i + 1) → (1 ≤ b ∧ b ≠ i + 1) → (1 ≤ c' ∧ c' ≠ i + 1) → a < b → b < c' →
        (∀ m : ℕ, m < 5 → m = 0 ∨ m = i + 1 ∨ m = a ∨ m = b ∨ m = c') →
        p[i]'(by omega) = p[i + 1]'(by omega) →
        (i = 0 ∨ p[0]'(lt5 hlen) < p[1]'(lt5 hlen)) →
        (i = 1 ∨ p[1]'(lt5 hlen) < p[2]'(lt5 hlen)) →
        (i = 2 ∨ p[2]'(lt5 hlen) < p[3]'(lt5 hlen)) →
        (i = 3 ∨ p[3]'(lt5 hlen) < p[4]'(lt5 hlen)) → Quandle.IsHayashi hconn := by
      intro i a b c' hi1 hic ha5 hb5 hc5 ha hb hc hab hbc hcov heq hs0 hs1 hs2 hs3
      refine isHayashi_of_profile_length_five_twoEqual hconn hlen i hi1 hic heq ?_
        ⟨a, lt5 hlen ha5⟩ ⟨b, lt5 hlen hb5⟩ ⟨c', lt5 hlen hc5⟩ ha hb hc hab hbc (fun k ↦ by
          have hk5 : k.1 < 5 := hlen ▸ k.2; simp only [Fin.ext_iff]; exact hcov k.1 hk5)
      intro j k hjk hnp; have hj5 : j.1 < 5 := hlen ▸ j.2; have hk5 : k.1 < 5 := hlen ▸ k.2
      dsimp only [p] at h01 h12 h23 h34 hs0 hs1 hs2 hs3
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3) with hj | hj | hj | hj <;>
        rcases (by omega : k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4) with hk | hk | hk | hk <;>
        simp [hj, hk] at hnp ⊢ <;> omega
    rcases Nat.eq_or_lt_of_le h01 with e01 | l01
    · rcases Nat.eq_or_lt_of_le h12 with e12 | l12
      · exact False.elim (hnot2 0 1 (by omega) (by omega) (by decide) e01 e12)
      · rcases Nat.eq_or_lt_of_le h23 with e23 | l23
        · exact False.elim (hnot2 0 2 (by omega) (by omega) (by decide) e01 e23)
        · rcases Nat.eq_or_lt_of_le h34 with e34 | l34
          · exact False.elim (hnot2 0 3 (by omega) (by omega) (by decide) e01 e34)
          · exact isHayashi_of_profile_length_five_case1 hconn hlen
              (e01.symm.trans hL0) (by dsimp only [p] at e01 l12 hL0; omega) l23 l34
    · rcases Nat.eq_or_lt_of_le h12 with e12 | l12
      · rcases Nat.eq_or_lt_of_le h23 with e23 | l23
        · exact False.elim (hnot2 1 2 (by omega) (by omega) (by decide) e12 e23)
        · rcases Nat.eq_or_lt_of_le h34 with e34 | l34
          · exact False.elim (hnot2 1 3 (by omega) (by omega) (by decide) e12 e34)
          · exact htwo 1 1 3 4 le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by omega) e12
              (Or.inr l01) (Or.inl rfl) (Or.inr l23) (Or.inr l34)
      · rcases Nat.eq_or_lt_of_le h23 with e23 | l23
        · rcases Nat.eq_or_lt_of_le h34 with e34 | l34
          · exact False.elim (hnot2 2 3 (by omega) (by omega) (by decide) e23 e34)
          · exact htwo 2 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) e23
              (Or.inr l01) (Or.inr l12) (Or.inl rfl) (Or.inr l34)
        · rcases Nat.eq_or_lt_of_le h34 with e34 | l34
          · exact htwo 3 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) e34
              (Or.inr l01) (Or.inr l12) (Or.inr l23) (Or.inl rfl)
          · exact isHayashi_of_profile_length_five_case5 hconn hlen
              (by dsimp only [p] at l01 hL0; omega) l12 l23 l34

/-- **Main Theorem (Theorem 1.3, `\label{thm:theone}`)**: Hayashi's conjecture holds for every
finite connected quandle whose profile length lies in `{3, 4, 5}`. -/
theorem hayashi_of_profile_length_in {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q)
    (hlen : (Quandle.profile Q hconn).length ∈ ({3, 4, 5} : Finset ℕ)) :
    Quandle.IsHayashi hconn := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlen
  rcases hlen with h3 | h4 | h5
  · exact isHayashi_of_profile_length_three hconn h3
  · exact isHayashi_of_profile_length_four hconn h4
  · exact isHayashi_of_profile_length_five hconn h5

/-- **Main Theorem (all `c ≤ 5`)**: Hayashi's conjecture holds for every finite connected quandle
whose profile has at most `5` cycle lengths. -/
theorem hayashi_of_profile_length_le_five {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hlen : (Quandle.profile Q hconn).length ≤ 5) :
    Quandle.IsHayashi hconn := by
  rcases (by omega : (Quandle.profile Q hconn).length ≤ 3 ∨
      (Quandle.profile Q hconn).length = 4 ∨ (Quandle.profile Q hconn).length = 5) with
    hle3 | h4 | h5
  · exact isHayashi_of_toFinset_card_le_three hconn ((List.toFinset_card_le _).trans hle3)
  · exact isHayashi_of_profile_length_four hconn h4
  · exact isHayashi_of_profile_length_five hconn h5

end MainTheorems

/-! ### Concrete Non-Degenerate Connected Quandle Witnesses (`c = 2, 3, 4, 5`) -/

section ConcreteWitnesses

private lemma profile_eq_of_seeds {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (x₀ : Q) (seeds : List (Q × ℕ)) (L : List ℕ)
    (hpos : ∀ p ∈ seeds, 0 < p.2 := by decide)
    (hfix : ∀ p ∈ seeds, (Rack.rightTrans x₀ ^ p.2) p.1 = p.1 := by decide)
    (hnodup : (seeds.map fun p ↦ ((List.range p.2).map fun n ↦
      (Rack.rightTrans x₀ ^ n) p.1).toFinset).Nodup := by decide)
    (hsum : ((seeds.map fun p ↦ ((List.range p.2).map fun n ↦
      (Rack.rightTrans x₀ ^ n) p.1).toFinset).map Finset.card).sum = Fintype.card Q := by decide)
    (hsort : ((seeds.map fun p ↦ ((List.range p.2).map fun n ↦
      (Rack.rightTrans x₀ ^ n) p.1).toFinset).map Finset.card).Pairwise (· ≤ ·) := by decide)
    (hL : ((seeds.map fun p ↦ ((List.range p.2).map fun n ↦
      (Rack.rightTrans x₀ ^ n) p.1).toFinset).map Finset.card) = L := by decide) :
    Quandle.profile Q hconn = L := by
  rw [← Quandle.pointCycleLengths_eq_profile hconn x₀, Quandle.pointCycleLengths_def]
  refine (cycleLengths_eq_of_orbits _ ?_ hnodup hsum hsort).trans hL
  intro O hO; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hO
  exact Equiv.Perm.mem_orbitsFinset.mpr
    ⟨p.1, permOrbit_eq_range_map (Rack.rightTrans x₀) p.1 p.2 (hpos p hp) (hfix p hp)⟩

/-- The dihedral quandle `Dihedral 3` is connected. -/
theorem dihedralThree_isConnected : Rack.IsConnected (Quandle.Dihedral 3) :=
  Quandle.isLatin_dihedral_three.isConnected

/-- The cycle profile of `Dihedral 3` is `[1, 2]` (`c = 2`). -/
theorem dihedralThree_profile :
    Quandle.profile (Quandle.Dihedral 3) dihedralThree_isConnected = [1, 2] :=
  profile_eq_of_seeds dihedralThree_isConnected (.ofZMod 0) [(.ofZMod 0, 1), (.ofZMod 1, 2)] [1, 2]

/-- `Dihedral 3` is a non-degenerate `c = 2` witness to `hayashi_of_profile_length_le_five`. -/
theorem dihedralThree_isHayashi : Quandle.IsHayashi dihedralThree_isConnected :=
  hayashi_of_profile_length_le_five dihedralThree_isConnected
    (by rw [dihedralThree_profile]; decide)

/-- The dihedral quandle `Dihedral 5` is connected. -/
theorem dihedralFive_isConnected : Rack.IsConnected (Quandle.Dihedral 5) :=
  (Quandle.isLatin_dihedral_of_odd (by decide : Odd 5)).isConnected

/-- The cycle profile of `Dihedral 5` is `[1, 2, 2]` (`c = 3`). -/
theorem dihedralFive_profile :
    Quandle.profile (Quandle.Dihedral 5) dihedralFive_isConnected = [1, 2, 2] :=
  profile_eq_of_seeds dihedralFive_isConnected (.ofZMod 0)
    [(.ofZMod 0, 1), (.ofZMod 1, 2), (.ofZMod 2, 2)] [1, 2, 2]

/-- `Dihedral 5` is a non-degenerate `c = 3` witness to `hayashi_of_profile_length_in`. -/
theorem dihedralFive_isHayashi : Quandle.IsHayashi dihedralFive_isConnected :=
  hayashi_of_profile_length_in dihedralFive_isConnected (by rw [dihedralFive_profile]; decide)

/-- Additive automorphism `(a, b, c) ↦ (b, a + b, -c)` on `ZMod 2 × ZMod 2 × ZMod 3`. -/
def affineOrder12Aut : AddAut (ZMod 2 × ZMod 2 × ZMod 3) where
  toFun p := (p.2.1, p.1 + p.2.1, -p.2.2)
  invFun p := (p.1 + p.2.1, p.1, -p.2.2)
  left_inv p := by rcases p with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  map_add' p q := by rcases p with ⟨a₁, b₁, c₁⟩; rcases q with ⟨a₂, b₂, c₂⟩; ext <;> dsimp <;> ring

/-- The order-12 affine quandle `AddAlexander (ZMod 2 × ZMod 2 × ZMod 3) affineOrder12Aut` is
connected. -/
theorem affineOrder12_isConnected :
    Rack.IsConnected (Quandle.AddAlexander (ZMod 2 × ZMod 2 × ZMod 3) affineOrder12Aut) := by
  rw [Rack.isConnected_addAlexander_iff]; intro q; refine ⟨affineOrder12Aut q, ?_⟩
  rcases q with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- The order-12 affine quandle has profile `[1, 2, 3, 6]` (`c = 4`). -/
theorem affineOrder12_profile :
    Quandle.profile (Quandle.AddAlexander (ZMod 2 × ZMod 2 × ZMod 3) affineOrder12Aut)
      affineOrder12_isConnected = [1, 2, 3, 6] :=
  profile_eq_of_seeds affineOrder12_isConnected (.ofVal (0, 0, 0))
    [(.ofVal (0, 0, 0), 1), (.ofVal (0, 0, 1), 2), (.ofVal (1, 0, 0), 3), (.ofVal (1, 0, 1), 6)]
    [1, 2, 3, 6]

/-- The order-12 affine quandle is a non-degenerate `c = 4` witness to
`hayashi_of_profile_length_in`. -/
theorem affineOrder12_isHayashi : Quandle.IsHayashi affineOrder12_isConnected :=
  hayashi_of_profile_length_in affineOrder12_isConnected (by rw [affineOrder12_profile]; decide)

/-- Additive automorphism `x ↦ 2 * x` on `ZMod 15` (inverse `x ↦ 8 * x`), yielding an order-15
affine quandle with the same order and profile `[1, 2, 4, 4, 4]` as `Q_{15,3}`. -/
def affineOrder15Aut : AddAut (ZMod 15) where
  toFun x := 2 * x
  invFun x := 8 * x
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_add' x y := mul_add 2 x y

/-- The order-15 affine quandle `AddAlexander (ZMod 15) affineOrder15Aut` is connected. -/
theorem affineOrder15_isConnected :
    Rack.IsConnected (Quandle.AddAlexander (ZMod 15) affineOrder15Aut) := by
  rw [Rack.isConnected_addAlexander_iff]; intro y; refine ⟨-y, ?_⟩; change -y - 2 * (-y) = y; ring

/-- The order-15 affine quandle has profile `[1, 2, 4, 4, 4]` (`c = 5`, matching `Q_{15,3}`). -/
theorem affineOrder15_profile :
    Quandle.profile (Quandle.AddAlexander (ZMod 15) affineOrder15Aut)
      affineOrder15_isConnected = [1, 2, 4, 4, 4] :=
  profile_eq_of_seeds affineOrder15_isConnected (.ofVal (0 : ZMod 15))
    [(.ofVal 0, 1), (.ofVal 5, 2), (.ofVal 3, 4), (.ofVal 1, 4), (.ofVal 7, 4)] [1, 2, 4, 4, 4]

/-- The order-15 affine quandle is a non-degenerate `c = 5` witness to
`hayashi_of_profile_length_in`. -/
theorem affineOrder15_isHayashi : Quandle.IsHayashi affineOrder15_isConnected :=
  hayashi_of_profile_length_in affineOrder15_isConnected (by rw [affineOrder15_profile]; decide)

end ConcreteWitnesses

end Papers.arxiv_2405_11660

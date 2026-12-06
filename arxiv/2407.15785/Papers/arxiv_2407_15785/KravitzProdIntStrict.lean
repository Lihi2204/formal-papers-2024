module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.ProductInt

import Papers.arxiv_2407_15785.KravitzProdIntTwoPointer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Strict and Nonnegative Cases for Additive Subset Sequenceability in `ℤ × H`

Helper lemmas reducing `GrahamSubsetConjectureFor H` to subset sequenceability in the `Z`-only,
`P`-only (`Z ∪ P`), and strict first-coordinate sum (`(∑ b ∈ Q, b).1 < (∑ a ∈ P, a).1`) cases of
finite subsets of `(ℤ × H) \ {(0, 0)}`, used by `KravitzProdInt`.

## Main declarations

- `exists_sequencing_list_of_graham`: transports a sequencing of `Z ⊆ {0} × H` from `H`.
- `list_reverse_subinterval_avoiding`: reverses a subinterval-zero-free list.
- `isAddSubsetSequenceable_int_prod_of_nonempty_pos_only`: `Z ∪ P` (`N = ∅`) case.
- `isAddSubsetSequenceable_of_neg_image`: negation transport on finite subsets of `ℤ × H`.
- `isAddSubsetSequenceable_int_prod_of_strict_sum_fst`: strict-sum `(∑ Q).1 < (∑ P).1` case.
-/

public section

namespace Papers.arxiv_2407_15785

universe u

section ZSequencing

lemma exists_sequencing_list_of_graham {H : Type u} [AddCommGroup H]
    (hH : GrahamSubsetConjectureFor H) (Z : Finset (ℤ × H)) (_hZ : Z.Nonempty)
    (hZ0 : ∀ z ∈ Z, z.1 = 0 ∧ z ≠ 0) :
    ∃ lz : List (ℤ × H), lz.Nodup ∧ (∀ x, x ∈ lz ↔ x ∈ Z) ∧
      (∀ i j : ℕ, i ≤ j → j < lz.length → ¬(i = 0 ∧ j + 1 = lz.length) →
        ((lz.take (j + 1)).drop i).sum ≠ 0) := by
  classical
  let Z₂ : Finset H := Z.image Prod.snd
  have hZ₂0 : (0 : H) ∉ Z₂ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨z₁, z₂⟩, hzZ, hz₂⟩
    have hz := hZ0 (z₁, z₂) hzZ
    have hz1 : z₁ = 0 := hz.1
    have hz2 : z₂ = 0 := hz₂
    subst hz1 hz2
    exact hz.2 rfl
  obtain ⟨m, a, ha⟩ := hH Z₂ hZ₂0
  let b : Fin m → ℤ × H := fun k ↦ (0, a k)
  let lz : List (ℤ × H) := List.ofFn b
  have hb_inj : Function.Injective b := fun i j hij ↦
    ha.injective (congrArg Prod.snd hij)
  have hlz_nd : lz.Nodup := (List.nodup_ofFn).mpr hb_inj
  have hlz_mem : ∀ x, x ∈ lz ↔ x ∈ Z := by
    intro ⟨x₁, x₂⟩
    simp only [lz, List.mem_ofFn, b]
    constructor
    · rintro ⟨k, hk⟩
      have hx1 : x₁ = 0 := (congrArg Prod.fst hk).symm
      have hx2 : a k = x₂ := congrArg Prod.snd hk
      have hak : a k ∈ (Z₂ : Set H) := ha.range_eq ▸ ⟨k, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hak) with ⟨⟨y₁, y₂⟩, hyZ, hy₂⟩
      have hy1 : y₁ = 0 := (hZ0 (y₁, y₂) hyZ).1
      subst hx1 hy1
      rwa [← hx2, ← hy₂]
    · intro hxZ
      have hx1 : x₁ = 0 := (hZ0 (x₁, x₂) hxZ).1
      have hx₂ : x₂ ∈ (Z₂ : Set H) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxZ)
      obtain ⟨k, hk⟩ := ha.range_eq ▸ hx₂
      exact ⟨k, Prod.ext hx1.symm hk⟩
  have ha_sub := (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero a).mp
    ⟨ha.partialSum_injective, fun i hi ↦ ha.partialSum_ne_zero hi⟩
  refine ⟨lz, hlz_nd, hlz_mem, fun i j hij hj hnot ↦ ?_⟩
  have hlen : lz.length = m := List.length_ofFn
  rw [list_take_drop_eq_ofFn lz hij hj]
  have hsub_eq : (List.ofFn (fun t : Fin (j + 1 - i) ↦ lz[i + t.1]'(by omega))).sum =
      (0, ∑ k ∈ Finset.Icc (⟨i, by omega⟩ : Fin m) ⟨j, by omega⟩, a k) := by
    rw [List.sum_ofFn]
    have heq : (∑ t : Fin (j + 1 - i), lz[i + t.1]'(by omega)) =
        ∑ k ∈ Finset.Icc (⟨i, by omega⟩ : Fin m) ⟨j, by omega⟩, b k := by
      refine Finset.sum_bij' (fun t _ ↦ ⟨i + t.1, by omega⟩)
        (fun k hk ↦ ⟨k.1 - i, by
          have hk' := Finset.mem_Icc.mp hk
          have h1 : i ≤ k.1 := hk'.1
          have h2 : k.1 ≤ j := hk'.2
          omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro _ _; simp only [Finset.mem_Icc, Fin.le_def]; omega
      · intro _ _; simp
      · intro _ _; exact Fin.ext (by dsimp only; omega)
      · intro k hk
        have h1 : i ≤ k.1 := (Finset.mem_Icc.mp hk).1
        exact Fin.ext (by dsimp only; omega)
      · intro t _
        simp [lz, b]
    rw [heq]
    exact Prod.ext (by simp [b, Prod.fst_sum]) (by simp [b, Prod.snd_sum])
  rw [hsub_eq]
  intro hzero
  exact ha_sub ⟨i, by omega⟩ ⟨j, by omega⟩ hij (by simpa [hlen] using hnot)
    (by simpa using congrArg Prod.snd hzero)

lemma list_reverse_subinterval_avoiding {H : Type u} [AddCommGroup H]
    (lz : List (ℤ × H))
    (hlz_sub : ∀ i j : ℕ, i ≤ j → j < lz.length → ¬(i = 0 ∧ j + 1 = lz.length) →
      ((lz.take (j + 1)).drop i).sum ≠ 0) :
    ∀ i j : ℕ, i ≤ j → j < lz.reverse.length → ¬(i = 0 ∧ j + 1 = lz.reverse.length) →
      ((lz.reverse.take (j + 1)).drop i).sum ≠ 0 := by
  intro i j hij hj hnot
  rw [List.length_reverse] at hj hnot
  let i' := lz.length - 1 - j
  let j' := lz.length - 1 - i
  have hj_le : j + 1 ≤ lz.reverse.length := by rw [List.length_reverse]; omega
  have hj'_le : j' + 1 ≤ lz.length := by dsimp only [j']; omega
  have hrev_eq : (lz.reverse.take (j + 1)).drop i = ((lz.take (j' + 1)).drop i').reverse := by
    refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
    · simp only [List.length_drop, List.length_take_of_le hj_le, List.length_take_of_le hj'_le,
        List.length_reverse, i', j']
      omega
    · simp only [List.getElem_drop, List.getElem_take, List.getElem_reverse,
        List.length_drop, List.length_take_of_le hj'_le]
      congr 1
      rw [List.length_drop, List.length_take_of_le hj_le] at hk1
      rw [List.length_reverse, List.length_drop, List.length_take_of_le hj'_le] at hk2
      dsimp only [i', j'] at hk2 ⊢
      omega
  rw [hrev_eq, (List.reverse_perm _).sum_eq]
  exact hlz_sub i' j' (by omega) (by omega) fun ⟨h1, h2⟩ ↦ hnot ⟨by omega, by omega⟩

end ZSequencing

section StrictCases

lemma isAddSubsetSequenceable_int_prod_of_nonempty_pos_only {H : Type u} [AddCommGroup H]
    (hH : GrahamSubsetConjectureFor H) (S : Finset (ℤ × H))
    (h0 : (0 : ℤ × H) ∉ S) (hP : (S.filter (fun x : ℤ × H ↦ 0 < x.1)).Nonempty)
    (hN : S.filter (fun x : ℤ × H ↦ x.1 < 0) = ∅) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  classical
  let Z := S.filter (fun x : ℤ × H ↦ x.1 = 0)
  let P := S.filter (fun x : ℤ × H ↦ 0 < x.1)
  by_cases hZe : Z = ∅
  · refine Finset.isAddSubsetSequenceable_int_prod_of_pos_fst S fun x hx ↦ ?_
    rcases lt_trichotomy x.1 0 with hlt | heq | hgt
    · have : x ∈ S.filter (fun y : ℤ × H ↦ y.1 < 0) := Finset.mem_filter.mpr ⟨hx, hlt⟩
      simp [hN] at this
    · have : x ∈ Z := Finset.mem_filter.mpr ⟨hx, heq⟩
      simp [hZe] at this
    · exact hgt
  have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZe
  have hZ0 : ∀ z ∈ Z, z.1 = 0 ∧ z ≠ 0 := fun z hz ↦
    ⟨(Finset.mem_filter.mp hz).2, fun h ↦ h0 (h ▸ (Finset.mem_filter.mp hz).1)⟩
  obtain ⟨lz, hlz_nd, hlz_mem, hlz_sub⟩ := exists_sequencing_list_of_graham hH Z hZne hZ0
  have hPpos : ∀ p ∈ P, (0 : ℤ) < p.1 := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hS_part : ∀ x, x ∈ S ↔ x ∈ Z ∨ x ∈ P := fun x ↦ by
    simp only [Z, P, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x.1 0 with hlt | heq | hgt
      · have : x ∈ S.filter (fun y : ℤ × H ↦ y.1 < 0) := Finset.mem_filter.mpr ⟨hx, hlt⟩
        simp [hN] at this
      · exact Or.inl ⟨hx, heq⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hZP_disj : ∀ x, x ∈ Z → x ∉ P := fun x hx1 hx2 ↦ by
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  by_cases hlz_sum : lz.sum = 0
  · have hlz_len2 : 2 ≤ lz.length := by
      by_contra hlt
      have hne : lz ≠ [] := fun h ↦ by
        obtain ⟨z, hz⟩ := hZne
        have := (hlz_mem z).mpr hz
        simp [h] at this
      have hlen1 : lz.length = 1 := by
        have := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨z, hz_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hzZ : z ∈ Z := (hlz_mem z).mp (by simp [hz_eq])
      have hz0 : z = 0 := by simpa [hz_eq] using hlz_sum
      exact (hZ0 z hzZ).2 hz0
    let lz_init := lz.dropLast
    let z_last := lz.getLast (by intro h; simp [h] at hlz_len2)
    have hlz_eq : lz = lz_init ++ [z_last] := (List.dropLast_append_getLast _).symm
    have hinit_len : lz_init.length = lz.length - 1 := List.length_dropLast
    obtain ⟨p₀, hp₀⟩ := hP
    let P' := P.erase p₀
    let wp := p₀ :: P'.toList
    have hwp_nd : wp.Nodup := List.nodup_cons.mpr ⟨by simp [P'], P'.nodup_toList⟩
    have hwp_mem : ∀ x, x ∈ wp ↔ x ∈ P := fun x ↦ by
      simp only [wp, P', List.mem_cons, Finset.mem_toList, Finset.mem_erase]
      refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ hp₀) (fun hx ↦ hx.2), fun hx ↦ ?_⟩
      by_cases hxp : x = p₀
      · exact Or.inl hxp
      · exact Or.inr ⟨hxp, hx⟩
    let w := lz_init ++ [p₀, z_last] ++ P'.toList
    have hzlast_Z : z_last ∈ Z := (hlz_mem z_last).mp (hlz_eq ▸ by simp)
    have hzlast_not_P : z_last ∉ P := hZP_disj z_last hzlast_Z
    have hw_nd : w.Nodup := by
      have hzlast_not_init : z_last ∉ lz_init := by
        have hnd := hlz_eq ▸ hlz_nd
        rw [List.nodup_append] at hnd
        exact fun h ↦ hnd.2.2 z_last h z_last (by simp) rfl
      have hinit_nd : lz_init.Nodup := (hlz_eq ▸ hlz_nd).of_append_left
      have hpz_nd : ([p₀, z_last] : List (ℤ × H)).Nodup :=
        List.nodup_cons.mpr ⟨fun h ↦ hzlast_not_P ((List.mem_singleton.mp h) ▸ hp₀),
          List.nodup_singleton _⟩
      have h1_nd : (lz_init ++ [p₀, z_last]).Nodup := by
        refine List.nodup_append.mpr ⟨hinit_nd, hpz_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        rcases List.mem_cons.mp hy with rfl | hy2
        · exact hZP_disj x ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ hx)) hp₀
        · rw [List.mem_singleton] at hy2
          subst hy2
          exact hzlast_not_init hx
      refine List.nodup_append.mpr ⟨h1_nd, P'.nodup_toList, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      have hyP : x ∈ P := Finset.mem_of_mem_erase (Finset.mem_toList.mp hy)
      have hy_nep₀ : x ≠ p₀ := Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hZP_disj x ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ hx1)) hyP
      · rcases List.mem_cons.mp hx2 with rfl | hx3
        · exact hy_nep₀ rfl
        · rw [List.mem_singleton] at hx3
          subst hx3
          exact hzlast_not_P hyP
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part x]
      simp only [w, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_toList, Finset.mem_erase, P']
      constructor
      · rintro ((hx | rfl | rfl) | ⟨_, hx⟩)
        · exact Or.inl ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ hx))
        · exact Or.inr hp₀
        · exact Or.inl hzlast_Z
        · exact Or.inr hx
      · rintro (hx | hx)
        · have hxlz := (hlz_mem x).mpr hx
          rw [hlz_eq, List.mem_append, List.mem_singleton] at hxlz
          rcases hxlz with h1 | rfl
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inr rfl))
        · by_cases hxp : x = p₀
          · subst hxp; exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr ⟨hxp, hx⟩
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj _ ↦ ?_
    have hmid_mem : ∀ x ∈ ([p₀, z_last] ++ P'.toList : List (ℤ × H)), x = z_last ∨ x ∈ P := by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_toList, Finset.mem_erase, P'] at hx
      rcases hx with (rfl | rfl) | ⟨_, hx⟩
      · exact Or.inr hp₀
      · exact Or.inl rfl
      · exact Or.inr hx
    have hzlast0 : z_last.1 = 0 := (hZ0 z_last hzlast_Z).1
    have hzlast_ne : z_last ≠ 0 := (hZ0 z_last hzlast_Z).2
    have hinit0 : ∀ x ∈ lz_init, x.1 = 0 := fun x hx ↦
      (hZ0 x ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ hx))).1
    have hsub_eq : w = lz_init ++ ([p₀, z_last] ++ P'.toList) := by simp [w, List.append_assoc]
    rw [hsub_eq] at hj ⊢
    rw [take_drop_append lz_init ([p₀, z_last] ++ P'.toList) hij hj]
    split_ifs with hj_lt hi_ge
    · have htake_eq : lz_init.take (j + 1) = lz.take (j + 1) := by
        rw [hlz_eq, List.take_append_of_le_length (by omega)]
      rw [htake_eq]
      exact hlz_sub i j hij (by omega) (by omega)
    · let r := i - lz_init.length
      let s := j - lz_init.length
      have hrs : r ≤ s := by omega
      have hs_lt : s < ([p₀, z_last] ++ P'.toList).length := by
        simp only [List.length_append] at hj ⊢; omega
      have hlen_s : j + 1 - lz_init.length = s + 1 := by omega
      rw [hlen_s]
      by_cases hr1 : r = 1 ∧ s = 1
      · rcases hr1 with ⟨hr_eq, hs_eq⟩
        have hdrop_eq : (([p₀, z_last] ++ P'.toList).take (s + 1)).drop r = [z_last] := by
          rw [hr_eq, hs_eq]
          simp
        rw [hdrop_eq]
        simpa using hzlast_ne
      · have hne_nil : (([p₀, z_last] ++ P'.toList).take (s + 1)).drop r ≠ [] :=
          List.ne_nil_of_length_pos (by
            rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
        have hhasP : ∃ x ∈ (([p₀, z_last] ++ P'.toList).take (s + 1)).drop r, x ∈ P := by
          by_contra hno
          push Not at hno
          have hall_z : ∀ x ∈ (([p₀, z_last] ++ P'.toList).take (s + 1)).drop r, x = z_last :=
            fun x hx ↦ (hmid_mem x (List.mem_of_mem_take (List.mem_of_mem_drop hx))).resolve_right
              (hno x hx)
          have hnd_sub : ((([p₀, z_last] ++ P'.toList).take (s + 1)).drop r).Nodup := by
            have h1 : ([p₀, z_last] ++ P'.toList).Nodup := by
              have := hw_nd
              rw [hsub_eq] at this
              exact this.of_append_right
            exact h1.take.drop
          have hlen_le1 : ((([p₀, z_last] ++ P'.toList).take (s + 1)).drop r).length ≤ 1 := by
            by_contra hgt1
            let sub := (([p₀, z_last] ++ P'.toList).take (s + 1)).drop r
            have hsub2 : 2 ≤ sub.length := by dsimp only [sub]; omega
            have h01 : sub[0]'(by omega) = sub[1]'(by omega) :=
              (hall_z _ (List.getElem_mem (by omega))).trans
                (hall_z _ (List.getElem_mem (by omega))).symm
            have hinj := (List.Nodup.getElem_inj_iff hnd_sub).mp h01
            simp at hinj
          have hlen1 : ((([p₀, z_last] ++ P'.toList).take (s + 1)).drop r).length = 1 := by
            have := List.length_pos_of_ne_nil hne_nil
            omega
          have hlen_eq :
              ((([p₀, z_last] ++ P'.toList).take (s + 1)).drop r).length = s + 1 - r := by
            rw [List.length_drop, List.length_take_of_le (by omega)]
          have hrs_eq : r = s := by omega
          have hidx : (([p₀, z_last] ++ P'.toList).take (s + 1)).drop r =
              [([p₀, z_last] ++ P'.toList)[r]] := by
            rw [← hrs_eq, list_take_drop_eq_ofFn _ le_rfl (by rw [hrs_eq]; exact hs_lt)]
            simp
          have hmem_r : ([p₀, z_last] ++ P'.toList)[r] = z_last :=
            hall_z _ (hidx ▸ List.mem_cons_self)
          rcases lt_trichotomy r 1 with hr0 | hr_eq1 | hrgt
          · have hr_z : r = 0 := by omega
            have hmem_0 : ([p₀, z_last] ++ P'.toList)[0] = z_last := by simpa [hr_z] using hmem_r
            simp only [List.cons_append, List.getElem_cons_zero] at hmem_0
            exact hzlast_not_P (hmem_0 ▸ hp₀)
          · exact hr1 ⟨hr_eq1, hrs_eq.symm.trans hr_eq1⟩
          · have hr_ge2 : 2 ≤ r := by omega
            have hget : ([p₀, z_last] ++ P'.toList)[r] =
                P'.toList[r - 2]'(by simp at hs_lt ⊢; omega) := by
              rw [List.getElem_append_right (by simp; omega)]
              simp
            rw [hget] at hmem_r
            have hzP' : z_last ∈ P'.toList := hmem_r ▸ List.getElem_mem (by simp at hs_lt ⊢; omega)
            exact hzlast_not_P (Finset.mem_of_mem_erase (Finset.mem_toList.mp hzP'))
        obtain ⟨x_p, hxp_sub, hxp_P⟩ := hhasP
        have hxp_pos : 0 < x_p.1 := hPpos x_p hxp_P
        have hlist_pos : ∀ (l : List (ℤ × H)), (∀ y ∈ l, (0 : ℤ) ≤ y.1) →
            (∃ y ∈ l, (0 : ℤ) < y.1) → 0 < l.sum.1 := by
          intro l hlnn ⟨y, hy, hypos⟩
          rw [list_sum_fst]
          induction l with
          | nil => simp at hy
          | cons b bs ih =>
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hy with hyb | hybs
            · subst hyb
              have h1 : 0 ≤ (bs.map Prod.fst).sum :=
                List.sum_nonneg fun z hz ↦ by
                  rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
                  exact hlnn v (List.mem_cons_of_mem y hv)
              omega
            · have hb_nn : 0 ≤ b.1 := hlnn b List.mem_cons_self
              have h1 := ih (fun v hv ↦ hlnn v (List.mem_cons_of_mem b hv)) hybs
              omega
        have hsub_fst_pos :
            0 < ((([p₀, z_last] ++ P'.toList).take (s + 1)).drop r).sum.1 := by
          refine hlist_pos _ (fun y hy ↦ ?_) ⟨x_p, hxp_sub, hxp_pos⟩
          rcases hmid_mem y (List.mem_of_mem_take (List.mem_of_mem_drop hy)) with rfl | hyP
          · exact hzlast0.ge
          · exact (hPpos y hyP).le
        intro hzero
        have hfst := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at hfst
        exact hsub_fst_pos.ne' hfst
    · have hp₀_mem : p₀ ∈ ([p₀, z_last] ++ P'.toList).take (j + 1 - lz_init.length) := by
        have hcons : ([p₀, z_last] ++ P'.toList).take (j + 1 - lz_init.length) =
            p₀ :: (([z_last] ++ P'.toList).take (j - lz_init.length)) := by
          rw [show j + 1 - lz_init.length = (j - lz_init.length) + 1 by omega]
          simp
        rw [hcons]
        exact List.mem_cons_self
      have hfst1 : (lz_init.drop i).sum.1 = 0 := by
        rw [list_sum_fst]
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact hinit0 x (List.mem_of_mem_drop hx)
      have hfst2_pos :
          0 < (([p₀, z_last] ++ P'.toList).take (j + 1 - lz_init.length)).sum.1 := by
        have hlist_pos : ∀ (l : List (ℤ × H)), (∀ y ∈ l, (0 : ℤ) ≤ y.1) →
            (∃ y ∈ l, (0 : ℤ) < y.1) → 0 < l.sum.1 := by
          intro l hlnn ⟨y, hy, hypos⟩
          rw [list_sum_fst]
          induction l with
          | nil => simp at hy
          | cons b bs ih =>
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hy with hyb | hybs
            · subst hyb
              have h1 : 0 ≤ (bs.map Prod.fst).sum :=
                List.sum_nonneg fun z hz ↦ by
                  rcases List.mem_map.mp hz with ⟨v, hv, rfl⟩
                  exact hlnn v (List.mem_cons_of_mem y hv)
              omega
            · have hb_nn : 0 ≤ b.1 := hlnn b List.mem_cons_self
              have h1 := ih (fun v hv ↦ hlnn v (List.mem_cons_of_mem b hv)) hybs
              omega
        refine hlist_pos _ (fun y hy ↦ ?_) ⟨p₀, hp₀_mem, hPpos p₀ hp₀⟩
        rcases hmid_mem y (List.mem_of_mem_take hy) with rfl | hyP
        · exact hzlast0.ge
        · exact (hPpos y hyP).le
      intro hzero
      have hfst := congrArg Prod.fst hzero
      rw [List.sum_append, Prod.fst_add, Prod.fst_zero, hfst1, zero_add] at hfst
      omega
  · let w := lz ++ P.toList
    have hw_nd : w.Nodup := by
      refine List.nodup_append.mpr ⟨hlz_nd, P.nodup_toList, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      exact hZP_disj x ((hlz_mem x).mp hx) (Finset.mem_toList.mp hy)
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part x]
      simp [w, hlz_mem]
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj hnot ↦ ?_
    rw [take_drop_append lz P.toList hij hj]
    split_ifs with hj_lt hi_ge
    · by_cases hfull : i = 0 ∧ j + 1 = lz.length
      · rcases hfull with ⟨rfl, hj_eq⟩
        rw [hj_eq, List.take_length, List.drop_zero]
        exact hlz_sum
      · exact hlz_sub i j hij hj_lt hfull
    · have htake_eq : 0 < ((P.toList.take (j + 1 - lz.length)).drop (i - lz.length)).sum.1 := by
        refine list_sum_fst_pos (List.ne_nil_of_length_pos ?_) fun p hp ↦ ?_
        · rw [List.length_drop, List.length_take_of_le (by
            simp only [w, List.length_append] at hj; omega)]
          omega
        · exact hPpos p (Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_of_mem_drop hp)))
      intro hzero
      have hfst := congrArg Prod.fst hzero
      rw [Prod.fst_zero] at hfst
      omega
    · have hfst1 : (lz.drop i).sum.1 = 0 := by
        rw [list_sum_fst]
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hZ0 x ((hlz_mem x).mp (List.mem_of_mem_drop hx))).1
      have hfst2 : 0 < (P.toList.take (j + 1 - lz.length)).sum.1 := by
        have hlen_eq : j + 1 - lz.length = (j - lz.length) + 1 := by omega
        rw [hlen_eq]
        refine list_take_succ_sum_fst_pos (fun p hp ↦ hPpos p (Finset.mem_toList.mp hp)) ?_
        simp only [w, List.length_append] at hj
        omega
      intro hzero
      have hfst := congrArg Prod.fst hzero
      rw [List.sum_append, Prod.fst_add, Prod.fst_zero, hfst1, zero_add] at hfst
      omega

lemma isAddSubsetSequenceable_of_neg_image {H : Type u} [AddCommGroup H] [DecidableEq H]
    (S : Finset (ℤ × H))
    (hneg : IsAddSubsetSequenceable ((S.image (-·) : Finset (ℤ × H)) : Set (ℤ × H))) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  let e : ℤ × H ≃+ ℤ × H := AddEquiv.neg (ℤ × H)
  have himg : (e '' (S : Set (ℤ × H))) = ((S.image (- ·) : Finset (ℤ × H)) : Set (ℤ × H)) := by
    ext x
    simp [e]
  exact (e.isAddSubsetSequenceable_image (S : Set (ℤ × H))).mp (himg ▸ hneg)

lemma isAddSubsetSequenceable_int_prod_of_strict_sum_fst {H : Type u} [AddCommGroup H]
    (hH : GrahamSubsetConjectureFor H) (S : Finset (ℤ × H))
    (h0 : (0 : ℤ × H) ∉ S) (P Q : Finset (ℤ × H)) (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (hPpos : ∀ a ∈ P, (0 : ℤ) < a.1) (hQpos : ∀ b ∈ Q, (0 : ℤ) < b.1)
    (hQP_lt : (∑ b ∈ Q, b).1 < (∑ a ∈ P, a).1)
    (hS_part : ∀ x, x ∈ S ↔ x.1 = 0 ∧ x ∈ S ∨ x ∈ P ∨ -x ∈ Q)
    (hPZ_disj : ∀ x, x ∈ P → x.1 ≠ 0)
    (hQZ_disj : ∀ x, -x ∈ Q → x.1 ≠ 0)
    (hPQ_disj : ∀ x, x ∈ P → -x ∉ Q) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  classical
  let Z := S.filter (fun x : ℤ × H ↦ x.1 = 0)
  have hZ0 : ∀ z ∈ Z, z.1 = 0 ∧ z ≠ 0 := fun z hz ↦
    ⟨(Finset.mem_filter.mp hz).2, fun h ↦ h0 (h ▸ (Finset.mem_filter.mp hz).1)⟩
  have hS_part' : ∀ x, x ∈ S ↔ x ∈ Z ∨ x ∈ P ∨ -x ∈ Q := fun x ↦ by
    simpa [Z, Finset.mem_filter, and_comm] using hS_part x
  by_cases hZe : Z = ∅
  · obtain ⟨lp, lq, hlp_perm, hlq_perm, hdisj⟩ :=
      exists_perm_disjoint_sums_shifted 0 rfl P.card P Q rfl hPne hQne hPpos hQpos hQP_lt
    let wn := lq.map (- ·)
    let w := lp ++ wn
    have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
    have hwn_nd : wn.Nodup :=
      (hlq_perm.nodup_iff.mpr Q.nodup_toList).map (fun _ _ h ↦ neg_inj.mp h)
    have hw_nd : w.Nodup := by
      refine List.nodup_append.mpr ⟨hlp_nd, hwn_nd, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have haP : -b ∈ P := Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx)
      have hbQ : b ∈ Q := Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb)
      have h1 := hPpos (-b) haP
      have h2 := hQpos b hbQ
      simp only [Prod.fst_neg] at h1
      omega
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part' x]
      have hxZ : x ∉ Z := by simp [hZe]
      simp only [hxZ, false_or, w, wn, List.mem_append, List.mem_map, hlp_perm.mem_iff,
        hlq_perm.mem_iff, Finset.mem_toList]
      constructor
      · rintro (h | ⟨b, hb, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (by simpa using hb)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨-x, h, neg_neg x⟩
    have hlp_pos : ∀ a ∈ lp, (0 : ℤ) < a.1 := fun a ha ↦
      hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hwn_neg : ∀ b ∈ wn, b.1 < (0 : ℤ) := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      have hq_pos := hQpos q (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hq))
      simp only [Prod.fst_neg]
      omega
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj _ ↦ ?_
    rw [take_drop_append lp wn hij hj]
    split_ifs with hj_lt hi_ge
    · have hne : (lp.take (j + 1)).drop i ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
      have hfst : 0 < ((lp.take (j + 1)).drop i).sum.1 :=
        list_sum_fst_pos hne fun a ha ↦ hlp_pos a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
      intro hzero
      have := congrArg Prod.fst hzero
      rw [Prod.fst_zero] at this
      omega
    · have hne : (wn.take (j + 1 - lp.length)).drop (i - lp.length) ≠ [] :=
        List.ne_nil_of_length_pos (by
          simp only [w, List.length_append] at hj
          rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
      have hfst : ((wn.take (j + 1 - lp.length)).drop (i - lp.length)).sum.1 < 0 :=
        list_sum_fst_neg hne fun b hb ↦
          hwn_neg b (List.mem_of_mem_take (List.mem_of_mem_drop hb))
      intro hzero
      have := congrArg Prod.fst hzero
      rw [Prod.fst_zero] at this
      omega
    · have hwn_sum_eq : (wn.take (j + 1 - lp.length)).sum =
          -(lq.take (j + 1 - lp.length)).sum := by
        dsimp only [wn]
        rw [← List.map_take, list_map_neg_sum]
      have h := hdisj i (by omega) (j - lp.length) (by
        simp only [w, List.length_append, wn, List.length_map] at hj
        omega)
      intro hzero
      apply h
      rw [← sub_eq_zero]
      calc (lp.drop i).sum - ((lq.take (j - lp.length + 1)).sum + 0)
          = (lp.drop i).sum + -(lq.take (j + 1 - lp.length)).sum := by
              rw [show j - lp.length + 1 = j + 1 - lp.length by omega]; abel
        _ = 0 := by rw [← hwn_sum_eq, ← List.sum_append]; exact hzero
  have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZe
  obtain ⟨lz, hlz_nd, hlz_mem, hlz_sub⟩ := exists_sequencing_list_of_graham hH Z hZne hZ0
  by_cases hlz_sum : lz.sum = 0
  · have hlz_len2 : 2 ≤ lz.length := by
      by_contra hlt
      have hne : lz ≠ [] := fun h ↦ by
        obtain ⟨z, hz⟩ := hZne
        have := (hlz_mem z).mpr hz
        simp [h] at this
      have hlen1 : lz.length = 1 := by
        have := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨z, hz_eq⟩ := List.length_eq_one_iff.mp hlen1
      exact (hZ0 z ((hlz_mem z).mp (by simp [hz_eq]))).2 (by simpa [hz_eq] using hlz_sum)
    let lz_init := lz.dropLast
    let z_last := lz.getLast (by intro h; simp [h] at hlz_len2)
    have hlz_eq : lz = lz_init ++ [z_last] := (List.dropLast_append_getLast _).symm
    have hzlast_Z : z_last ∈ Z := (hlz_mem z_last).mp (hlz_eq ▸ by simp)
    have hzlast0 : z_last.1 = 0 := (hZ0 z_last hzlast_Z).1
    have hzlast_ne : z_last ≠ 0 := (hZ0 z_last hzlast_Z).2
    have hneg_zlast_fst : (-z_last).1 = 0 := by simp [hzlast0]
    obtain ⟨lp, lq, hlp_perm, hlq_perm, hdisj⟩ :=
      exists_perm_disjoint_sums_shifted (-z_last) hneg_zlast_fst P.card P Q rfl hPne hQne
        hPpos hQpos hQP_lt
    let wn := lq.map (-·)
    let w := lz_init ++ lp ++ [z_last] ++ wn
    have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
    have hwn_nd : wn.Nodup :=
      (hlq_perm.nodup_iff.mpr Q.nodup_toList).map (fun _ _ h ↦ neg_inj.mp h)
    have hinit_nd : lz_init.Nodup := (hlz_eq ▸ hlz_nd).of_append_left
    have hw_nd : w.Nodup := by
      have hz_not_init : z_last ∉ lz_init := by
        have hnd := hlz_eq ▸ hlz_nd
        rw [List.nodup_append] at hnd
        exact fun h ↦ hnd.2.2 z_last h z_last (by simp) rfl
      have h1 : (lz_init ++ lp).Nodup := by
        refine List.nodup_append.mpr ⟨hinit_nd, hlp_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        exact hPZ_disj x (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hy))
          (hZ0 x ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ hx))).1
      have h2 : (lz_init ++ lp ++ [z_last]).Nodup := by
        refine List.nodup_append.mpr ⟨h1, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        subst hxy hy
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hz_not_init hx1
        · exact hPZ_disj z_last (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx2)) hzlast0
      refine List.nodup_append.mpr ⟨h2, hwn_nd, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hbQ : b ∈ Q := Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb)
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_append.mp hx1 with hx11 | hx12
        · exact hQZ_disj (-b) (by simpa using hbQ)
            (hZ0 (-b) ((hlz_mem (-b)).mp (hlz_eq ▸ List.mem_append_left _ hx11))).1
        · exact hPQ_disj (-b) (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx12)) (by simpa using hbQ)
      · rw [List.mem_singleton] at hx2
        exact hQZ_disj (-b) (by simpa using hbQ) (hx2 ▸ hzlast0)
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part' x]
      simp only [w, wn, List.mem_append, List.mem_singleton, List.mem_map, hlp_perm.mem_iff,
        hlq_perm.mem_iff, Finset.mem_toList]
      constructor
      · rintro (((h | h) | rfl) | ⟨b, hb, rfl⟩)
        · exact Or.inl ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl hzlast_Z
        · exact Or.inr (Or.inr (by simpa using hb))
      · rintro (hx | hx | hx)
        · have hxlz := (hlz_mem x).mpr hx
          rw [hlz_eq, List.mem_append, List.mem_singleton] at hxlz
          rcases hxlz with h1 | rfl
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inr ⟨-x, hx, neg_neg x⟩
    have hinit0 : ∀ x ∈ lz_init, x.1 = 0 := fun x hx ↦
      (hZ0 x ((hlz_mem x).mp (hlz_eq ▸ List.mem_append_left _ hx))).1
    have hlp_pos : ∀ a ∈ lp, (0 : ℤ) < a.1 := fun a ha ↦
      hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hwn_neg : ∀ b ∈ wn, b.1 < (0 : ℤ) := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      have hq_pos := hQpos q (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hq))
      simp only [Prod.fst_neg]
      omega
    have hlp_sum : lp.sum = ∑ a ∈ P, a := by rw [hlp_perm.sum_eq, Finset.sum_toList]
    have hw_assoc : w = lz_init ++ (lp ++ ([z_last] ++ wn)) := by
      simp [w, List.append_assoc]
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj _ ↦ ?_
    rw [hw_assoc] at hj ⊢
    rw [take_drop_append lz_init (lp ++ ([z_last] ++ wn)) hij hj]
    split_ifs with hj_lt hi_ge
    · have htake_eq : lz_init.take (j + 1) = lz.take (j + 1) := by
        rw [hlz_eq, List.take_append_of_le_length (by
          have hlen : lz_init.length = lz.length - 1 := List.length_dropLast
          omega)]
      rw [htake_eq]
      exact hlz_sub i j hij (by
        have hlen : lz_init.length = lz.length - 1 := List.length_dropLast
        omega) (by
        have hlen : lz_init.length = lz.length - 1 := List.length_dropLast
        omega)
    · let r := i - lz_init.length
      let s := j - lz_init.length
      have hrs : r ≤ s := by omega
      have hs_lt : s < (lp ++ ([z_last] ++ wn)).length := by
        simp only [List.length_append] at hj ⊢; omega
      rw [show j + 1 - lz_init.length = s + 1 by omega]
      rw [take_drop_append lp ([z_last] ++ wn) hrs hs_lt]
      split_ifs with hs_lt' hr_ge
      · have hne : (lp.take (s + 1)).drop r ≠ [] := List.ne_nil_of_length_pos (by
          rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
        have hfst : 0 < ((lp.take (s + 1)).drop r).sum.1 :=
          list_sum_fst_pos hne fun a ha ↦ hlp_pos a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
        intro hzero
        have := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at this
        omega
      · let r' := r - lp.length
        let s' := s - lp.length
        have hrs' : r' ≤ s' := by omega
        have hs'_lt : s' < ([z_last] ++ wn).length := by
          simp only [List.length_append] at hs_lt ⊢; omega
        rw [show s + 1 - lp.length = s' + 1 by omega]
        rw [take_drop_append [z_last] wn hrs' hs'_lt]
        split_ifs with hs'_lt' hr'_ge
        · have hr0 : r' = 0 := by simp at hs'_lt'; omega
          have hs0 : s' = 0 := by simp at hs'_lt'; omega
          rw [hr0, hs0]
          simpa using hzlast_ne
        · simp only [List.length_singleton]
          have hne : (wn.take (s' + 1 - 1)).drop (r' - 1) ≠ [] := List.ne_nil_of_length_pos (by
            rw [List.length_drop, List.length_take_of_le (by
              simp only [List.length_cons, List.length_nil] at hs'_lt' hr'_ge
              simp only [List.length_cons, List.length_nil, List.length_append] at hs'_lt
              omega)]
            simp only [List.length_cons, List.length_nil] at hr'_ge
            omega)
          have hfst : ((wn.take (s' + 1 - 1)).drop (r' - 1)).sum.1 < 0 :=
            list_sum_fst_neg hne fun b hb ↦
              hwn_neg b (List.mem_of_mem_take (List.mem_of_mem_drop hb))
          intro hzero
          have := congrArg Prod.fst hzero
          rw [Prod.fst_zero] at this
          exact hfst.ne this
        · simp only [List.length_singleton]
          have hne : (wn.take (s' + 1 - 1)).sum.1 < 0 := by
            have hr0 : r' = 0 := by simp at hr'_ge; omega
            have hs'_ge1 : 1 ≤ s' := by simp at hs'_lt'; omega
            have hne_wn : wn.take (s' + 1 - 1) ≠ [] := List.ne_nil_of_length_pos (by
              rw [List.length_take_of_le (by
                simp only [List.length_cons, List.length_nil, List.length_append] at hs'_lt
                omega)]
              omega)
            exact list_sum_fst_neg hne_wn fun b hb ↦ hwn_neg b (List.mem_of_mem_take hb)
          have hr0 : r' = 0 := by simp at hr'_ge; omega
          rw [hr0]
          simp only [List.drop_zero, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          intro hzero
          have := congrArg Prod.fst hzero
          rw [Prod.fst_add, hzlast0, zero_add, Prod.fst_zero] at this
          omega
      · have hs_ge : lp.length ≤ s := by omega
        rcases eq_or_lt_of_le hs_ge with hs_eq | hs_gt
        · rw [List.sum_append]
          have htake1 : ([z_last] ++ wn).take (s + 1 - lp.length) = [z_last] := by
            rw [hs_eq, Nat.add_sub_cancel_left]
            simp
          rw [htake1, List.sum_singleton]
          have hfst : 0 < (lp.drop r).sum.1 := list_drop_sum_fst_pos hlp_pos (by omega)
          intro hzero
          have := congrArg Prod.fst hzero
          rw [Prod.fst_add, hzlast0, add_zero, Prod.fst_zero] at this
          omega
        · let s'' := s - lp.length - 1
          have htake2 : ([z_last] ++ wn).take (s + 1 - lp.length) =
              z_last :: wn.take (s'' + 1) := by
            rw [show s + 1 - lp.length = (s'' + 1) + 1 by omega]
            simp
          rw [htake2, List.sum_append, List.sum_cons]
          have hwn_sum_eq : (wn.take (s'' + 1)).sum = -(lq.take (s'' + 1)).sum := by
            dsimp only [wn]
            rw [← List.map_take, list_map_neg_sum]
          rw [hwn_sum_eq]
          have h := hdisj r (by omega) s'' (by
            simp only [List.length_append, List.length_cons, List.length_nil, wn,
              List.length_map] at hs_lt
            omega)
          intro hzero
          apply h
          rw [← sub_eq_zero]
          calc (lp.drop r).sum - ((lq.take (s'' + 1)).sum + (-z_last))
              = (lp.drop r).sum + (z_last + -(lq.take (s'' + 1)).sum) := by abel
            _ = 0 := hzero
    · have hfst1 : (lz_init.drop i).sum.1 = 0 := by
        rw [list_sum_fst]
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact hinit0 x (List.mem_of_mem_drop hx)
      let k := j + 1 - lz_init.length
      have hk_pos : 0 < k := by omega
      have htake_pos : 0 < ((lp ++ ([z_last] ++ wn)).take k).sum.1 := by
        by_cases hk_le : k ≤ lp.length
        · rw [List.take_append_of_le_length hk_le]
          exact list_sum_fst_pos (List.ne_nil_of_length_pos (by
            rw [List.length_take_of_le hk_le]; omega))
            fun a ha ↦ hlp_pos a (List.mem_of_mem_take ha)
        · rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,
            Prod.fst_add, hlp_sum]
          have hrem_nn : - (∑ b ∈ Q, b).1 ≤
              (([z_last] ++ wn).take (k - lp.length)).sum.1 := by
            cases hkl : k - lp.length with
            | zero => omega
            | succ m =>
              rw [List.singleton_append]
              simp only [List.take_succ_cons, List.sum_cons, Prod.fst_add, hzlast0, zero_add]
              have hneg_wn : - (wn.take m).sum.1 ≤ (∑ b ∈ Q, b).1 := by
                have h1 : (wn.take m).sum = -(lq.take m).sum := by
                  dsimp only [wn]
                  rw [← List.map_take, list_map_neg_sum]
                rw [h1, Prod.fst_neg, neg_neg]
                have hle := list_take_sum_fst_le
                  (fun b hb ↦ hQpos b (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb))) m
                rwa [hlq_perm.sum_eq, Finset.sum_toList] at hle
              omega
          omega
      intro hzero
      have hfst := congrArg Prod.fst hzero
      rw [List.sum_append, Prod.fst_add, Prod.fst_zero, hfst1, zero_add] at hfst
      exact htake_pos.ne' hfst
  · obtain ⟨lp, lq, hlp_perm, hlq_perm, hdisj⟩ :=
      exists_perm_disjoint_sums_shifted 0 rfl P.card P Q rfl hPne hQne hPpos hQpos hQP_lt
    let wn := lq.map (-·)
    let w := lz ++ lp ++ wn
    have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
    have hwn_nd : wn.Nodup :=
      (hlq_perm.nodup_iff.mpr Q.nodup_toList).map (fun _ _ h ↦ neg_inj.mp h)
    have hw_nd : w.Nodup := by
      have h1 : (lz ++ lp).Nodup := by
        refine List.nodup_append.mpr ⟨hlz_nd, hlp_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        exact hPZ_disj x (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hy))
          (hZ0 x ((hlz_mem x).mp hx)).1
      refine List.nodup_append.mpr ⟨h1, hwn_nd, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hbQ : b ∈ Q := Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb)
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hQZ_disj (-b) (by simpa using hbQ) (hZ0 (-b) ((hlz_mem (-b)).mp hx1)).1
      · exact hPQ_disj (-b) (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx2)) (by simpa using hbQ)
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part' x]
      have hxZ : x ∈ Z ↔ x ∈ lz := (hlz_mem x).symm
      simp only [w, wn, List.mem_append, List.mem_map, hlz_mem, hlp_perm.mem_iff,
        hlq_perm.mem_iff, Finset.mem_toList]
      constructor
      · rintro ((h | h) | ⟨b, hb, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simpa using hb))
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨-x, h, neg_neg x⟩
    have hlp_pos : ∀ a ∈ lp, (0 : ℤ) < a.1 := fun a ha ↦
      hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hwn_neg : ∀ b ∈ wn, b.1 < (0 : ℤ) := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      have hq_pos := hQpos q (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hq))
      simp only [Prod.fst_neg]
      omega
    have hlp_sum : lp.sum = ∑ a ∈ P, a := by rw [hlp_perm.sum_eq, Finset.sum_toList]
    have hw_assoc : w = lz ++ (lp ++ wn) := by simp [w, List.append_assoc]
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj _ ↦ ?_
    rw [hw_assoc] at hj ⊢
    rw [take_drop_append lz (lp ++ wn) hij hj]
    split_ifs with hj_lt hi_ge
    · by_cases hfull : i = 0 ∧ j + 1 = lz.length
      · rcases hfull with ⟨rfl, hj_eq⟩
        rw [hj_eq, List.take_length, List.drop_zero]
        exact hlz_sum
      · exact hlz_sub i j hij hj_lt hfull
    · let r := i - lz.length
      let s := j - lz.length
      have hrs : r ≤ s := by omega
      have hs_lt : s < (lp ++ wn).length := by
        simp only [List.length_append] at hj ⊢; omega
      rw [show j + 1 - lz.length = s + 1 by omega]
      rw [take_drop_append lp wn hrs hs_lt]
      split_ifs with hs_lt' hr_ge
      · have hne : (lp.take (s + 1)).drop r ≠ [] := List.ne_nil_of_length_pos (by
          rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
        have hfst : 0 < ((lp.take (s + 1)).drop r).sum.1 :=
          list_sum_fst_pos hne fun a ha ↦ hlp_pos a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
        intro hzero
        have := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at this
        omega
      · have hne : (wn.take (s + 1 - lp.length)).drop (r - lp.length) ≠ [] :=
          List.ne_nil_of_length_pos (by
            rw [List.length_drop, List.length_take_of_le (by
              simp only [List.length_append] at hs_lt; omega)]; omega)
        have hfst : ((wn.take (s + 1 - lp.length)).drop (r - lp.length)).sum.1 < 0 :=
          list_sum_fst_neg hne fun b hb ↦
            hwn_neg b (List.mem_of_mem_take (List.mem_of_mem_drop hb))
        intro hzero
        have := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at this
        omega
      · have hwn_sum_eq : (wn.take (s + 1 - lp.length)).sum =
            -(lq.take (s + 1 - lp.length)).sum := by
          dsimp only [wn]
          rw [← List.map_take, list_map_neg_sum]
        have h := hdisj r (by omega) (s - lp.length) (by
          simp only [List.length_append, wn, List.length_map] at hs_lt
          omega)
        intro hzero
        apply h
        rw [← sub_eq_zero]
        calc (lp.drop r).sum - ((lq.take (s - lp.length + 1)).sum + 0)
            = (lp.drop r).sum + -(lq.take (s + 1 - lp.length)).sum := by
                rw [show s - lp.length + 1 = s + 1 - lp.length by omega]; abel
          _ = 0 := by rw [← hwn_sum_eq, ← List.sum_append]; exact hzero
    · have hfst1 : (lz.drop i).sum.1 = 0 := by
        rw [list_sum_fst]
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hZ0 x ((hlz_mem x).mp (List.mem_of_mem_drop hx))).1
      let k := j + 1 - lz.length
      have hk_pos : 0 < k := by omega
      have htake_pos : 0 < ((lp ++ wn).take k).sum.1 := by
        by_cases hk_le : k ≤ lp.length
        · rw [List.take_append_of_le_length hk_le]
          exact list_sum_fst_pos (List.ne_nil_of_length_pos (by
            rw [List.length_take_of_le hk_le]; omega))
            fun a ha ↦ hlp_pos a (List.mem_of_mem_take ha)
        · rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,
            Prod.fst_add, hlp_sum]
          have h1 : (wn.take (k - lp.length)).sum = -(lq.take (k - lp.length)).sum := by
            dsimp only [wn]
            rw [← List.map_take, list_map_neg_sum]
          rw [h1, Prod.fst_neg]
          have hle := list_take_sum_fst_le
            (fun b hb ↦ hQpos b (Finset.mem_toList.mp (hlq_perm.mem_iff.mp hb))) (k - lp.length)
          rw [hlq_perm.sum_eq, Finset.sum_toList] at hle
          omega
      intro hzero
      have hfst := congrArg Prod.fst hzero
      rw [List.sum_append, Prod.fst_add, Prod.fst_zero, hfst1, zero_add] at hfst
      exact htake_pos.ne' hfst

end StrictCases

end Papers.arxiv_2407_15785

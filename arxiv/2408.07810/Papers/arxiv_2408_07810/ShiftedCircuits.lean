module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FlaggedWeyl.Diagram
public import PaperLib.GroupTheory.Perm.Bruhat
public import Papers.arxiv_2408_07810.BlockDecomposition

import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.Matroid.ShiftedDuality

/-!
# Independence and Circuit Characterization of Shifted Matroids

Formalizes the circuit characterization of shifted matroids from Section 2.1 of Ethan Partida,
*Shifted and threshold matroids* (`arXiv:2408.07810v2`, `submission.tex`, Lemma 2.11
and the `⟨2468⟩` example, L310–343), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.lowerSchubertMatroid_indep_iff_card_filter_ge`
- `Papers.arxiv_2408_07810.lowerSchubertMatroid_indep_suffix_iff`
- `Papers.arxiv_2408_07810.lowerSchubertMatroid_indep_nonempty_iff`
- `Papers.arxiv_2408_07810.lowerSchubertMatroid_isCircuit_iff`
- `Papers.arxiv_2408_07810.lowerSchubertMatroid_isCircuit_insert_blockSuffix`
- `Papers.arxiv_2408_07810.lowerSchubertMatroid_2468_circuits`
-/

public section

namespace Papers.arxiv_2408_07810

private def topElements {n : ℕ} (T : Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin T.card)).filter fun j ↦ T.card - m ≤ j.val).image
    (T.orderEmbOfFin rfl)

private theorem topElements_subset {n : ℕ} (T : Finset (Fin n)) (m : ℕ) :
    topElements T m ⊆ T := fun _ hx ↦ by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem T rfl j

private theorem card_topElements {n : ℕ} {T : Finset (Fin n)} {m : ℕ} (hm : m ≤ T.card) :
    (topElements T m).card = m := by
  rw [topElements, Finset.card_image_of_injective _ (T.orderEmbOfFin rfl).injective]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T.card)))
    (p := fun j : Fin T.card ↦ T.card - m ≤ j.val)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hc
  rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.sub_le T.card m)] at hc; omega

private theorem sep_topElements {n : ℕ} (T : Finset (Fin n)) (m : ℕ) :
    ∀ x ∈ T \ topElements T m, ∀ y ∈ topElements T m, x < y := fun x hx y hy ↦ by
  have hx_img : x ∈ (Finset.univ : Finset (Fin T.card)).image (T.orderEmbOfFin rfl) := by
    rw [Finset.image_orderEmbOfFin_univ]; exact (Finset.mem_sdiff.mp hx).1
  obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx_img
  have hix : ix.val < T.card - m := by
    by_contra hge; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr
      ⟨ix, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩, rfl⟩)
  obtain ⟨iy, hiy, rfl⟩ := Finset.mem_image.mp hy
  exact (T.orderEmbOfFin rfl).strictMono
    (Fin.lt_def.mpr (lt_of_lt_of_le hix (Finset.mem_filter.mp hiy).2))

private theorem topElements_eq_of_suffix {n : ℕ} {T S : Finset (Fin n)} (hST : S ⊆ T)
    (hsep : ∀ x ∈ T \ S, ∀ y ∈ S, x < y) : S = topElements T S.card := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [card_topElements (Finset.card_le_card hST)])
  have hy_img : y ∈ (Finset.univ : Finset (Fin T.card)).image (T.orderEmbOfFin rfl) := by
    rw [Finset.image_orderEmbOfFin_univ]; exact hST hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy_img
  refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  by_contra hlt; push Not at hlt
  have hsub : ((Finset.univ : Finset (Fin T.card)).filter fun i ↦ j.val ≤ i.val).image
      (T.orderEmbOfFin rfl) ⊆ S := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; by_contra hzS
    exact not_le_of_gt (hsep _ (Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem T rfl i, hzS⟩) _ hy)
      ((T.orderEmbOfFin rfl).monotone (Fin.le_def.mpr (Finset.mem_filter.mp hi).2))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (T.orderEmbOfFin rfl).injective] at hcard
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T.card)))
    (p := fun i : Fin T.card ↦ j.val ≤ i.val)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hc
  rw [Fin.card_filter_val_lt, Nat.min_eq_right j.isLt.le] at hc; omega

/-- Upper-threshold count characterization of independence in `Matroid.lowerSchubertMatroid T`. -/
theorem lowerSchubertMatroid_indep_iff_card_filter_ge {n : ℕ} (T I : Finset (Fin n)) :
    (Matroid.lowerSchubertMatroid T).Indep (I : Set (Fin n)) ↔
      I.card ≤ T.card ∧ ∀ x : Fin n, (I.filter (x ≤ ·)).card ≤ (T.filter (x ≤ ·)).card := by
  rw [Matroid.lowerSchubertMatroid_indep_finset_iff]
  refine ⟨fun ⟨B, hBT, hIB⟩ ↦ ?_, fun ⟨hm, hle⟩ ↦ ?_⟩
  · obtain ⟨hcard, hflt⟩ := (Finset.galeLe_iff_card_filter_ge B T).mp hBT
    exact ⟨hcard ▸ Finset.card_le_card hIB, fun x ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ hIB)).trans (hflt x)⟩
  · let U := Finset.univ \ I
    have hUcard : T.card - I.card ≤ U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ T; simp at this; omega
    let P := ((Finset.univ : Finset (Fin U.card)).filter fun j ↦ j.val < T.card - I.card).image
      (U.orderEmbOfFin rfl)
    have hPU : P ⊆ U := fun _ hx ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem U rfl j
    have hdisj : Disjoint I P :=
      Finset.disjoint_left.mpr fun _ hxI hxP ↦ (Finset.mem_sdiff.mp (hPU hxP)).2 hxI
    have hPcard : P.card = T.card - I.card := by
      rw [Finset.card_image_of_injective _ (U.orderEmbOfFin rfl).injective,
        Fin.card_filter_val_lt, Nat.min_eq_right hUcard]
    refine ⟨I ∪ P, (Finset.galeLe_iff_card_filter_ge (I ∪ P) T).mpr
      ⟨by rw [Finset.card_union_of_disjoint hdisj, hPcard]; omega, fun x ↦ ?_⟩,
      Finset.subset_union_left⟩
    by_cases hall : Finset.univ.filter (· < x) ⊆ I ∪ P
    · have hlt_le : (T.filter (· < x)).card ≤ ((I ∪ P).filter (· < x)).card :=
        Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr
          ⟨hall (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩),
            (Finset.mem_filter.mp hy).2⟩
      have h1 := Finset.card_filter_add_card_filter_not (s := I ∪ P) (p := (x ≤ ·))
      have h2 := Finset.card_filter_add_card_filter_not (s := T) (p := (x ≤ ·))
      have hcIP : (I ∪ P).card = T.card := by
        rw [Finset.card_union_of_disjoint hdisj, hPcard]; omega
      simp only [not_le] at h1 h2; omega
    · have hPempty : P.filter (x ≤ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp hxp; apply hall; intro u hu
        have hux := (Finset.mem_filter.mp hu).2
        by_cases huI : u ∈ I
        · exact Finset.mem_union_left P huI
        · have hu_img :
              u ∈ (Finset.univ : Finset (Fin U.card)).image (U.orderEmbOfFin rfl) := by
            rw [Finset.image_orderEmbOfFin_univ]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huI⟩
          obtain ⟨ju, _, rfl⟩ := Finset.mem_image.mp hu_img
          obtain ⟨jp, hjp, rfl⟩ := Finset.mem_image.mp hp
          have hjlt : ju < jp := (U.orderEmbOfFin rfl).lt_iff_lt.mp (lt_of_lt_of_le hux hxp)
          exact Finset.mem_union_right I (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
              lt_trans (Fin.lt_def.mp hjlt) (Finset.mem_filter.mp hjp).2⟩))
      rw [Finset.filter_union, hPempty, Finset.union_empty]; exact hle x

/-- Suffix characterization of independence in `Matroid.lowerSchubertMatroid T`: `I` is
independent iff it is Gale-below a suffix of `T` of the same cardinality. -/
theorem lowerSchubertMatroid_indep_suffix_iff {n : ℕ} (T I : Finset (Fin n)) :
    (Matroid.lowerSchubertMatroid T).Indep (I : Set (Fin n)) ↔
      ∃ S ⊆ T, S.card = I.card ∧ (∀ x ∈ T \ S, ∀ y ∈ S, x < y) ∧ I.GaleLe S := by
  refine ⟨fun hind ↦ ?_, fun ⟨S, hST, _, _, hIS⟩ ↦ ?_⟩
  · obtain ⟨hm, hflt⟩ := (lowerSchubertMatroid_indep_iff_card_filter_ge T I).mp hind
    refine ⟨topElements T I.card, topElements_subset T I.card, card_topElements hm,
      sep_topElements T I.card,
      (Finset.galeLe_iff_card_filter_ge I _).mpr ⟨(card_topElements hm).symm, fun x ↦ ?_⟩⟩
    by_cases hsub : T.filter (x ≤ ·) ⊆ topElements T I.card
    · exact (hflt x).trans (Finset.card_le_card fun z hz ↦
        Finset.mem_filter.mpr ⟨hsub hz, (Finset.mem_filter.mp hz).2⟩)
    · have hall_top : topElements T I.card ⊆ (topElements T I.card).filter (x ≤ ·) := by
        intro y hy; refine Finset.mem_filter.mpr ⟨hy, ?_⟩
        obtain ⟨w, hw, hwnot⟩ := Finset.not_subset.mp hsub
        exact (Finset.mem_filter.mp hw).2.trans (sep_topElements T I.card w
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hwnot⟩) y hy).le
      calc (I.filter (x ≤ ·)).card ≤ I.card := Finset.card_filter_le _ _
        _ = (topElements T I.card).card := (card_topElements hm).symm
        _ ≤ ((topElements T I.card).filter (x ≤ ·)).card := Finset.card_le_card hall_top
  · rw [lowerSchubertMatroid_indep_iff_card_filter_ge]
    obtain ⟨hc, hflt⟩ := (Finset.galeLe_iff_card_filter_ge I S).mp hIS
    exact ⟨hc ▸ Finset.card_le_card hST, fun x ↦
      (hflt x).trans (Finset.card_le_card (Finset.filter_subset_filter _ hST))⟩

/-- Explicit suffix comparison for nonempty independent sets in `Matroid.lowerSchubertMatroid T`. -/
theorem lowerSchubertMatroid_indep_nonempty_iff {n : ℕ} (T : Finset (Fin n)) {I : Finset (Fin n)}
    (hI : I.Nonempty) :
    (Matroid.lowerSchubertMatroid T).Indep (I : Set (Fin n)) ↔
      ∃ h : I.card ≤ T.card,
        I.GaleLe (T.filter fun x ↦
          T.orderEmbOfFin rfl ⟨T.card - I.card,
            Nat.sub_lt (lt_of_lt_of_le hI.card_pos h) hI.card_pos⟩ ≤ x) := by
  have hflt_eq : ∀ h : I.card ≤ T.card,
      (T.filter fun x ↦ T.orderEmbOfFin rfl ⟨T.card - I.card,
          Nat.sub_lt (lt_of_lt_of_le hI.card_pos h) hI.card_pos⟩ ≤ x) =
        topElements T I.card := fun h ↦ by
    ext x; constructor
    · intro hx
      rw [Finset.mem_filter] at hx; obtain ⟨hxT, hle⟩ := hx
      have hx_img : x ∈ (Finset.univ : Finset (Fin T.card)).image (T.orderEmbOfFin rfl) := by
        rwa [Finset.image_orderEmbOfFin_univ]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx_img
      rw [topElements, Finset.mem_image]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_def.mp ((T.orderEmbOfFin rfl).le_iff_le.mp hle)⟩, rfl⟩
    · intro hx
      rw [topElements, Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.orderEmbOfFin_mem T rfl j,
        (T.orderEmbOfFin rfl).monotone (Fin.le_def.mpr hj.2)⟩
  rw [lowerSchubertMatroid_indep_suffix_iff]
  refine ⟨fun ⟨S, hST, hSc, hsep, hIS⟩ ↦ ?_, fun ⟨h, hIS⟩ ↦ ?_⟩
  · have hm : I.card ≤ T.card := hSc ▸ Finset.card_le_card hST
    exact ⟨hm, (hflt_eq hm) ▸ hSc ▸ (topElements_eq_of_suffix hST hsep) ▸ hIS⟩
  · rw [hflt_eq h] at hIS
    exact ⟨topElements T I.card, topElements_subset T I.card, card_topElements h,
      sep_topElements T I.card, hIS⟩

/-- **Circuit characterization for shifted matroids**. -/
theorem lowerSchubertMatroid_isCircuit_iff {n : ℕ} (T C : Finset (Fin n)) :
    (Matroid.lowerSchubertMatroid T).IsCircuit (C : Set (Fin n)) ↔
      ∃ hC : C.Nonempty,
        (C.card = 1 ∧ ∀ t ∈ T, t < C.min' hC) ∨
          (2 ≤ C.card ∧ T.Nonempty ∧
            ∃ i : Fin (blocks T).length,
              C.card = (blockSuffix T i.val).card + 1 ∧
                (C.erase (C.min' hC)).GaleLe (blockSuffix T i.val) ∧
                ∀ hi : 0 < i.val,
                  ((blocks T)[i.val - 1]'(by omega)).max'
                    (getElem_blocks_nonempty (i.val - 1) (by omega)) < C.min' hC) := by
  have hcirc_fin : (Matroid.lowerSchubertMatroid T).IsCircuit (C : Set (Fin n)) ↔
      ¬ (Matroid.lowerSchubertMatroid T).Indep (C : Set (Fin n)) ∧
        ∀ e ∈ C, (Matroid.lowerSchubertMatroid T).Indep
          ((C.erase e : Finset (Fin n)) : Set (Fin n)) := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep,
      ← Matroid.not_indep_iff (by simp [Matroid.lowerSchubertMatroid_ground])]
    exact and_congr_right fun _ ↦
      ⟨fun h e he ↦ by simpa [Finset.coe_erase] using h e (Finset.mem_coe.mpr he),
       fun h e he ↦ by simpa [Finset.coe_erase] using h e (Finset.mem_coe.mp he)⟩
  by_cases hC : C.Nonempty
  · rw [hcirc_fin]; let c₀ := C.min' hC; have hc₀ : c₀ ∈ C := Finset.min'_mem C hC
    have hall_erase_iff : (∀ e ∈ C, (Matroid.lowerSchubertMatroid T).Indep
          ((C.erase e : Finset (Fin n)) : Set (Fin n))) ↔
        (Matroid.lowerSchubertMatroid T).Indep ((C.erase c₀ : Finset (Fin n)) : Set (Fin n)) := by
      refine ⟨fun h ↦ h c₀ hc₀, fun hc₀_ind e he ↦ ?_⟩
      by_cases hec : e = c₀; · exact hec ▸ hc₀_ind
      have heq : C.erase e = insert c₀ ((C.erase c₀).erase e) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hxe, hxC⟩ ↦ if hxc : x = c₀ then Or.inl hxc else Or.inr ⟨hxe, hxc, hxC⟩,
          by rintro (rfl | ⟨hxe, _, hxC⟩); exacts [⟨Ne.symm hec, hc₀⟩, ⟨hxe, hxC⟩]⟩
      have hgle : (C.erase e).GaleLe (C.erase c₀) := heq ▸ Finset.insert_erase_galeLe
        (Finset.min'_le C e he) (Finset.mem_erase.mpr ⟨hec, he⟩) (Finset.notMem_erase c₀ C)
      obtain ⟨S, hST, hSc, hsep, hCS⟩ :=
        (lowerSchubertMatroid_indep_suffix_iff T (C.erase c₀)).mp hc₀_ind
      exact (lowerSchubertMatroid_indep_suffix_iff T (C.erase e)).mpr
        ⟨S, hST, hSc.trans hgle.card_eq.symm, hsep, hgle.trans hCS⟩
    rw [hall_erase_iff]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hC)) with hcard1 | hcard2
    · have hC_eq : C = {c₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc₀, fun x hx ↦ by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1.symm; simp_all⟩
      have hnot_ind_iff : ¬ (Matroid.lowerSchubertMatroid T).Indep (C : Set (Fin n)) ↔
          ∀ t ∈ T, t < c₀ := by
        rw [hC_eq, Finset.coe_singleton, Matroid.indep_singleton,
          Matroid.not_isNonloop_iff (by simp [Matroid.lowerSchubertMatroid_ground]),
          Matroid.lowerSchubertMatroid_isLoop_iff]
        exact ⟨by rintro (rfl | h); exacts [fun _ ht ↦ (Finset.notMem_empty _ ht).elim, h], Or.inr⟩
      exact ⟨fun ⟨hdep, _⟩ ↦ ⟨hC, Or.inl ⟨hcard1.symm, hnot_ind_iff.mp hdep⟩⟩,
        fun ⟨_, hor⟩ ↦ hor.elim
          (fun ⟨_, hlt⟩ ↦ ⟨hnot_ind_iff.mpr hlt, by simp [hC_eq, Matroid.empty_indep]⟩)
          fun ⟨h2, _⟩ ↦ by omega⟩
    · have hcard_er : (C.erase c₀).card = C.card - 1 := Finset.card_erase_of_mem hc₀
      have hflt_er_le_c0 : ∀ {x : Fin n}, x ≤ c₀ →
          ((C.erase c₀).filter (x ≤ ·)).card = C.card - 1 := fun hx ↦ by
        rw [Finset.filter_true_of_mem fun y hy ↦
          hx.trans (Finset.min'_le C y (Finset.mem_of_mem_erase hy)), hcard_er]
      have hflt_C_le_c0 : ∀ {x : Fin n}, x ≤ c₀ → (C.filter (x ≤ ·)).card = C.card := fun hx ↦ by
        rw [Finset.filter_true_of_mem fun y hy ↦ hx.trans (Finset.min'_le C y hy)]
      have hflt_C_gt_c0 : ∀ {x : Fin n}, c₀ < x →
          (C.filter (x ≤ ·)).card = ((C.erase c₀).filter (x ≤ ·)).card := fun hx ↦ by
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hyC, hxy⟩ ↦ ⟨⟨(lt_of_lt_of_le hx hxy).ne', hyC⟩, hxy⟩,
          fun ⟨⟨_, hyC⟩, hxy⟩ ↦ ⟨hyC, hxy⟩⟩
      constructor
      · rintro ⟨hnot_ind, hind_erase⟩
        obtain ⟨hm_le, hflt_er⟩ := (lowerSchubertMatroid_indep_iff_card_filter_ge T (C.erase c₀)).mp
          hind_erase
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨hC, Or.inr ⟨hcard2, hTne, ?_⟩⟩
        rw [hcard_er] at hm_le
        rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
        · refine ⟨⟨0, length_blocks_pos_iff.mpr hTne⟩, by simp; omega, ?_,
            fun hi ↦ (Nat.not_lt_zero 0 hi).elim⟩
          rw [blockSuffix_zero]
          exact (Finset.galeLe_iff_card_filter_ge (C.erase c₀) T).mpr ⟨by omega, hflt_er⟩
        · have hnot_c0 : (T.filter (c₀ ≤ ·)).card < C.card := by
            by_contra hge; push Not at hge; apply hnot_ind
            rw [lowerSchubertMatroid_indep_iff_card_filter_ge]; refine ⟨by omega, fun x ↦ ?_⟩
            rcases le_or_gt x c₀ with hx | hx
            · rw [hflt_C_le_c0 hx]
              exact hge.trans (Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hy).1, hx.trans (Finset.mem_filter.mp hy).2⟩)
            · rw [hflt_C_gt_c0 hx]; exact hflt_er x
          have hT_c0_eq : (T.filter (c₀ ≤ ·)).card = C.card - 1 :=
            le_antisymm (by omega) ((hflt_er_le_c0 le_rfl).symm.trans_le (hflt_er c₀))
          let S := T.filter (c₀ ≤ ·)
          have hSne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; omega)
          let s₀ := S.min' hSne; have hs₀S := Finset.min'_mem S hSne
          have hs₀T := (Finset.mem_filter.mp hs₀S).1
          have hc₀_le_s₀ := (Finset.mem_filter.mp hs₀S).2
          have hc₀_not_T : c₀ ∉ T := fun hc₀T ↦ by
            have hne_er : (C.erase c₀).Nonempty := Finset.card_pos.mp (by omega)
            let c₁ := (C.erase c₀).min' hne_er; have hc1_mem := Finset.min'_mem _ hne_er
            have hc0_lt_c1 : c₀ < c₁ := lt_of_le_of_ne
              (Finset.min'_le C _ (Finset.mem_of_mem_erase hc1_mem))
              (Ne.symm (Finset.mem_erase.mp hc1_mem).1)
            have hsub : (C.erase c₀).card ≤ (T.filter (c₁ ≤ ·)).card := by
              have h1 := hflt_er c₁
              rwa [Finset.filter_true_of_mem fun y hy ↦ Finset.min'_le _ y hy] at h1
            have hss : T.filter (c₁ ≤ ·) ⊂ T.filter (c₀ ≤ ·) :=
              ⟨fun y hy ↦ Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp hy).1, hc0_lt_c1.le.trans (Finset.mem_filter.mp hy).2⟩,
                fun hrev ↦ not_le_of_gt hc0_lt_c1
                  (Finset.mem_filter.mp (hrev (Finset.mem_filter.mpr ⟨hc₀T, le_rfl⟩))).2⟩
            have := Finset.card_lt_card hss; omega
          have hs₀_pred : ∀ p : Fin n, p.val + 1 = s₀.val → p ∉ T := fun p hp hpT ↦ by
            have hpc₀ : p < c₀ := by
              by_contra hge; push Not at hge
              have := Fin.le_def.mp (Finset.min'_le S p (Finset.mem_filter.mpr ⟨hpT, hge⟩)); omega
            have hc0p := Fin.lt_def.mp (lt_of_le_of_ne hc₀_le_s₀ fun h ↦ hc₀_not_T (h ▸ hs₀T))
            have := Fin.lt_def.mp hpc₀; omega
          obtain ⟨i, hi, hs₀_in⟩ := mem_blocks_index_of_mem hs₀T
          have hmin_i : ((blocks T)[i]'hi).min' (getElem_blocks_nonempty i hi) = s₀ := by
            refine le_antisymm (Finset.min'_le _ s₀ hs₀_in) ?_
            by_contra hlt; push Not at hlt
            have hs0_pos : 0 < s₀.val := by
              have := Fin.lt_def.mp hlt; omega
            let p : Fin n := ⟨s₀.val - 1, by have := s₀.isLt; omega⟩
            have hp_mem : p ∈ (blocks T)[i]'hi :=
              (isContiguousFinset_iff.mp (getElem_blocks_isContiguousFinset i hi)).2
                (Finset.min'_mem _ _) hs₀_in
                (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; dsimp [p]; omega))
                (Fin.le_def.mpr (by dsimp [p]; omega))
            exact hs₀_pred p (by dsimp [p]; omega) (getElem_blocks_subset i hi hp_mem)
          have hsuf_eq : blockSuffix T i = S := by
            rw [blockSuffix_eq_filter_ge_min' T hi, hmin_i]; ext y; simp only [S, Finset.mem_filter]
            exact ⟨fun ⟨hyT, hle⟩ ↦ ⟨hyT, hc₀_le_s₀.trans hle⟩,
              fun ⟨hyT, hle⟩ ↦ ⟨hyT, Finset.min'_le S y (Finset.mem_filter.mpr ⟨hyT, hle⟩)⟩⟩
          have hsuf_card : (blockSuffix T i).card = C.card - 1 := hsuf_eq ▸ hT_c0_eq
          have hi_pos : 0 < i := by
            by_contra hi0; have hie : i = 0 := by omega
            subst hie; rw [blockSuffix_zero] at hsuf_card; omega
          have hprev_lt : ((blocks T)[i - 1]'(by omega)).max'
              (getElem_blocks_nonempty (i - 1) (by omega)) < c₀ := by
            by_contra hge; push Not at hge
            have hle := Finset.min'_le S _ (Finset.mem_filter.mpr
              ⟨getElem_blocks_subset (i - 1) (by omega) (Finset.max'_mem _ _), hge⟩)
            have hsep := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := i - 1) (by omega)
            have hmin_eq' : (((blocks T)[i - 1 + 1]'(by omega)).min'
                (getElem_blocks_nonempty (i - 1 + 1) (by omega))) = s₀ := by
              rw [← hmin_i]; congr 2; omega
            rw [hmin_eq'] at hsep; have := Fin.le_def.mp hle; omega
          refine ⟨⟨i, hi⟩, by dsimp; omega,
            (Finset.galeLe_iff_card_filter_ge (C.erase c₀) (blockSuffix T i)).mpr
              ⟨by omega, fun x ↦ ?_⟩, fun _ ↦ hprev_lt⟩
          rw [hsuf_eq]
          rcases le_or_gt x c₀ with hx | hx
          · rw [hflt_er_le_c0 hx]
            have hS_sub : S ⊆ S.filter (x ≤ ·) := fun y hy ↦
              Finset.mem_filter.mpr ⟨hy, hx.trans (Finset.mem_filter.mp hy).2⟩
            have hcardS : (S.filter (x ≤ ·)).card = C.card - 1 :=
              le_antisymm ((Finset.card_filter_le _ _).trans_eq hT_c0_eq)
                (hT_c0_eq ▸ Finset.card_le_card hS_sub)
            rw [hcardS]
          · exact (hflt_er x).trans (Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                hx.le.trans (Finset.mem_filter.mp hy).2⟩, (Finset.mem_filter.mp hy).2⟩)
      · rintro ⟨_, ⟨hcard1', _⟩ | ⟨_, _, i, hcard_eq, hgle, hprev⟩⟩
        · omega
        · have hsep_suf : ∀ x ∈ T \ blockSuffix T i.val, ∀ y ∈ blockSuffix T i.val, x < y := by
            intro x hx y hy; rw [blockSuffix_eq_filter_ge_min' T i.isLt] at hx hy
            exact lt_of_lt_of_le (lt_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hx).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hge⟩))
              (Finset.mem_filter.mp hy).2
          refine ⟨fun hindC ↦ ?_, (lowerSchubertMatroid_indep_suffix_iff T (C.erase c₀)).mpr
            ⟨blockSuffix T i.val, blockSuffix_subset T i.val, by omega, hsep_suf, hgle⟩⟩
          obtain ⟨hmC, hfltC⟩ := (lowerSchubertMatroid_indep_iff_card_filter_ge T C).mp hindC
          rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
          · rw [hi0, blockSuffix_zero] at hcard_eq; omega
          · have hprev_lt := hprev hipos
            have hsub : T.filter (c₀ ≤ ·) ⊆ blockSuffix T i.val := fun y hy ↦ by
              rw [blockSuffix_eq_filter_ge_min' T i.isLt, Finset.mem_filter]
              refine ⟨(Finset.mem_filter.mp hy).1, ?_⟩
              obtain ⟨q, hq, hyB⟩ := mem_blocks_index_of_mem (Finset.mem_filter.mp hy).1
              have hqi : i.val ≤ q := by
                by_contra hlt; push Not at hlt
                have hle_prev : y ≤ ((blocks T)[i.val - 1]).max'
                    (getElem_blocks_nonempty (i.val - 1) (by omega)) := by
                  rcases eq_or_lt_of_le (show q ≤ i.val - 1 by omega) with rfl | hqlt
                  · exact Finset.le_max' _ _ hyB
                  · have := val_add_one_lt_of_lt_blocks hqlt
                      (by omega : i.val - 1 < (blocks T).length) hyB
                      (Finset.max'_mem _ (getElem_blocks_nonempty (i.val - 1) (by omega)))
                    exact Fin.le_def.mpr (by omega)
                exact not_lt_of_ge (hle_prev.trans' (Finset.mem_filter.mp hy).2) hprev_lt
              rcases eq_or_lt_of_le hqi with rfl | hiq
              · exact Finset.min'_le _ _ hyB
              · have := val_add_one_lt_of_lt_blocks hiq hq
                  (Finset.min'_mem _ (getElem_blocks_nonempty i.val i.isLt)) hyB
                exact Fin.le_def.mpr (by omega)
            have h1 := hflt_C_le_c0 (le_rfl : c₀ ≤ c₀) ▸ hfltC c₀
            have h2 := Finset.card_le_card hsub; omega
  · exact ⟨fun h ↦ (hC (Finset.coe_nonempty.mp h.nonempty)).elim, fun ⟨h, _⟩ ↦ (hC h).elim⟩

/-- Direct constructor showing that inserting a valid minimal element `v` before `blockSuffix T i`
yields a circuit of `Matroid.lowerSchubertMatroid T`. -/
theorem lowerSchubertMatroid_isCircuit_insert_blockSuffix {n : ℕ} {T : Finset (Fin n)}
    (i : Fin (blocks T).length) {v : Fin n}
    (hv_lt : v < ((blocks T)[i.val]).min' (getElem_blocks_nonempty i.val i.isLt))
    (hv_gt : ∀ hi : 0 < i.val,
      ((blocks T)[i.val - 1]'(by omega)).max'
        (getElem_blocks_nonempty (i.val - 1) (by omega)) < v) :
    (Matroid.lowerSchubertMatroid T).IsCircuit
      ((insert v (blockSuffix T i.val) : Finset (Fin n)) : Set (Fin n)) := by
  have hTne : T.Nonempty := length_blocks_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have hS_eq := blockSuffix_eq_filter_ge_min' T i.isLt
  have hv_notS : v ∉ blockSuffix T i.val := by
    rw [hS_eq, Finset.mem_filter]; exact fun ⟨_, hle⟩ ↦ not_le_of_gt hv_lt hle
  have hS_ne : (blockSuffix T i.val).Nonempty :=
    ⟨((blocks T)[i.val]).min' (getElem_blocks_nonempty i.val i.isLt), by
      rw [hS_eq]; exact Finset.mem_filter.mpr
        ⟨getElem_blocks_subset i.val i.isLt (Finset.min'_mem _ _), le_rfl⟩⟩
  have hC_ne := Finset.insert_nonempty v (blockSuffix T i.val)
  have hmin_C : (insert v (blockSuffix T i.val)).min' hC_ne = v :=
    le_antisymm (Finset.min'_le _ v (Finset.mem_insert_self v _))
      (Finset.le_min' _ hC_ne v fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ le_rfl)
        fun hyS ↦ hv_lt.le.trans (Finset.mem_filter.mp (hS_eq ▸ hyS)).2)
  have hC_card := Finset.card_insert_of_notMem hv_notS
  have hS_pos : 1 ≤ (blockSuffix T i.val).card := Finset.card_pos.mpr hS_ne
  rw [lowerSchubertMatroid_isCircuit_iff]
  refine ⟨hC_ne, Or.inr ⟨by omega, hTne, i, hC_card, ?_, fun hi ↦ ?_⟩⟩
  · rw [hmin_C, Finset.erase_insert hv_notS]
  · rw [hmin_C]; exact hv_gt hi

private theorem card_filter_le_of_galeLe {n : ℕ} {C S : Finset (Fin n)} {hC : C.Nonempty}
    (hgle : (C.erase (C.min' hC)).GaleLe S) {x : Fin n} (hx : C.min' hC < x) :
    (C.filter (x ≤ ·)).card ≤ (S.filter (x ≤ ·)).card := by
  have hsub : C.filter (x ≤ ·) ⊆ (C.erase (C.min' hC)).filter (x ≤ ·) := fun y hy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(lt_of_lt_of_le hx
      (Finset.mem_filter.mp hy).2).ne', (Finset.mem_filter.mp hy).1⟩,
      (Finset.mem_filter.mp hy).2⟩
  exact (Finset.card_le_card hsub).trans (((Finset.galeLe_iff_card_filter_ge _ _).mp hgle).2 x)

private theorem min'_lt_of_galeLe_card_filter {n : ℕ} {C S : Finset (Fin n)} {hC : C.Nonempty}
    (hgle : (C.erase (C.min' hC)).GaleLe S) {x : Fin n}
    (hcard : (S.filter (x ≤ ·)).card + 1 < C.card) : C.min' hC < x := by
  by_contra hge; push Not at hge
  have hsub : C.erase (C.min' hC) ⊆ (C.erase (C.min' hC)).filter (x ≤ ·) := fun y hy ↦
    Finset.mem_filter.mpr ⟨hy, hge.trans (Finset.min'_le C y (Finset.mem_of_mem_erase hy))⟩
  have h1 := Finset.card_le_card hsub
  have h2 := ((Finset.galeLe_iff_card_filter_ge _ _).mp hgle).2 x
  have h3 := Finset.card_erase_of_mem (Finset.min'_mem C hC); omega

private def suf2468 : Fin 4 → Finset (Fin 8)
  | 0 => {1, 3, 5, 7}
  | 1 => {3, 5, 7}
  | 2 => {5, 7}
  | 3 => {7}

/-- Explicit classification of all circuits of `⟨2468⟩` (`{1, 3, 5, 7}` on `Fin 8`). -/
theorem lowerSchubertMatroid_2468_circuits :
    let T : Finset (Fin 8) := {1, 3, 5, 7}
    let M := Matroid.lowerSchubertMatroid T
    (∀ C : Finset (Fin 8), M.IsCircuit (C : Set (Fin 8)) → 2 ≤ C.card ∧ C.card ≤ 5) ∧
      {C : Finset (Fin 8) | C.card = 2 ∧ M.IsCircuit (C : Set (Fin 8))} =
        ({{6, 7}} : Set (Finset (Fin 8))) ∧
      {C : Finset (Fin 8) | C.card = 3 ∧ M.IsCircuit (C : Set (Fin 8))} =
        ({{4, 5, 6}, {4, 5, 7}} : Set (Finset (Fin 8))) ∧
      {C : Finset (Fin 8) | C.card = 4 ∧ M.IsCircuit (C : Set (Fin 8))} =
        ({{2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 4, 7}, {2, 3, 5, 6},
          {2, 3, 5, 7}} : Set (Finset (Fin 8))) ∧
      ∀ C : Finset (Fin 8),
        (C.card = 5 ∧ M.IsCircuit (C : Set (Fin 8))) ↔
          ∃ a b c : Fin 8, 2 ≤ a.val ∧ a.val ≤ 3 ∧ a < b ∧ b.val ≤ 5 ∧ b < c ∧
            C = {0, 1, a, b, c} := by
  let T : Finset (Fin 8) := {1, 3, 5, 7}; let M := Matroid.lowerSchubertMatroid T
  have hblk : blocks T = [{1}, {3}, {5}, {7}] := by rw [blocks_def]; decide
  have hsuf : ∀ i : Fin 4, blockSuffix T i.val = suf2468 i := fun i ↦ by
    fin_cases i <;> rw [blockSuffix_def, hblk] <;> decide
  have hsuf_card : ∀ i : Fin 4, (suf2468 i).card = 4 - i.val := fun i ↦ by
    fin_cases i <;> decide
  have hmax : ∀ (i : ℕ) (hi : i < 3), ((blocks T)[i]'(by rw [hblk]; simp; omega)).max'
      (getElem_blocks_nonempty i (by rw [hblk]; simp; omega)) = ⟨2 * i + 1, by omega⟩ :=
    fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [hblk]
  have hcirc_iff : ∀ C : Finset (Fin 8), M.IsCircuit (C : Set (Fin 8)) ↔
      ∃ hC : C.Nonempty, ∃ i : Fin 4, C.card = 5 - i.val ∧
        (C.erase (C.min' hC)).GaleLe (suf2468 i) ∧
        (0 < i.val → 2 * i.val - 1 < (C.min' hC).val) := fun C ↦ by
    rw [show M = Matroid.lowerSchubertMatroid T from rfl, lowerSchubertMatroid_isCircuit_iff]
    constructor
    · rintro ⟨hC, ⟨_, hlp⟩ | ⟨_, _, ⟨idx, hidx⟩, hcard, hgle, hprev⟩⟩
      · have := hlp 7 (by simp [T]); have := (C.min' hC).isLt; omega
      · have hidx4 : idx < 4 := by simpa [hblk] using hidx
        have hsuf_eq : blockSuffix T idx = suf2468 ⟨idx, hidx4⟩ := hsuf ⟨idx, hidx4⟩
        have hsc : (blockSuffix T idx).card = 4 - idx := by
          rw [hsuf_eq]; exact hsuf_card ⟨idx, hidx4⟩
        have hcard' : C.card = 5 - idx := by rw [hcard, hsc]; omega
        refine ⟨hC, ⟨idx, hidx4⟩, hcard', hsuf_eq ▸ hgle, fun hpos ↦ ?_⟩
        have hp := hprev hpos
        rw [hmax (idx - 1) (by omega)] at hp
        have hlt : 2 * (idx - 1) + 1 < (C.min' hC).val := by
          simpa only [Fin.lt_def, Fin.val_mk] using hp
        have hidx_pos : 0 < idx := hpos
        change 2 * idx - 1 < (C.min' hC).val
        omega
    · rintro ⟨hC, i, hcard, hgle, hprev⟩
      have hi_len : i.val < (blocks T).length := by rw [hblk]; simp
      have hsc := hsuf_card i; have hilt := i.isLt
      refine ⟨hC, Or.inr ⟨by omega, ⟨1, by simp [T]⟩, ⟨i.val, hi_len⟩,
        by rw [hsuf i, hsc]; omega, hsuf i ▸ hgle, fun hpos ↦ ?_⟩⟩
      have hbd : 2 * i.val - 1 < (C.min' hC).val := hprev hpos
      have hm_eq : ((blocks T)[i.val - 1]'(by rw [hblk]; simp; omega)).max'
          (getElem_blocks_nonempty (i.val - 1) (by rw [hblk]; simp; omega)) =
          ⟨2 * (i.val - 1) + 1, by omega⟩ := hmax (i.val - 1) (by omega)
      change ((blocks T)[i.val - 1]'(by omega)).max' _ < C.min' hC
      rw [hm_eq]; refine Fin.lt_def.mpr ?_
      change 2 * (i.val - 1) + 1 < (C.min' hC).val
      have hi_pos : 0 < i.val := hpos
      omega
  have hbound : ∀ C : Finset (Fin 8), M.IsCircuit (C : Set (Fin 8)) → 2 ≤ C.card ∧ C.card ≤ 5 :=
    fun C hC ↦ by
      obtain ⟨_, i, hc, _, _⟩ := (hcirc_iff C).mp hC
      have := i.isLt; omega
  have hc2_eq : {C : Finset (Fin 8) | C.card = 2 ∧ M.IsCircuit (C : Set (Fin 8))} =
      ({{6, 7}} : Set (Finset (Fin 8))) := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨hc2, hC⟩; obtain ⟨hCne, i, hcard, _, hprev⟩ := (hcirc_iff C).mp hC
      have hi3 : i = 3 := Fin.ext (by have := i.isLt; dsimp; omega)
      have hmin : 5 < (C.min' hCne).val := by simpa [hi3] using hprev (by rw [hi3]; decide)
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp [hc2])
      have := Fin.le_def.mp (Finset.min'_le C y hy); have := y.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · rintro rfl; exact ⟨by decide, (hcirc_iff _).mpr ⟨⟨6, by simp⟩, 3, by decide,
        by change ({6, 7} : Finset (Fin 8)).erase 6 |>.GaleLe {7}; decide, fun _ ↦ by decide⟩⟩
  have hc3_eq : {C : Finset (Fin 8) | C.card = 3 ∧ M.IsCircuit (C : Set (Fin 8))} =
      ({{4, 5, 6}, {4, 5, 7}} : Set (Finset (Fin 8))) := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hc3, hC⟩; obtain ⟨hCne, i, hcard, hgle, hprev⟩ := (hcirc_iff C).mp hC
      have hi2 : i = 2 := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi2] at hgle
      have hmin : 3 < (C.min' hCne).val := by simpa [hi2] using hprev (by rw [hi2]; decide)
      have hc0_lt6 : C.min' hCne < 6 := min'_lt_of_galeLe_card_filter hgle
        (by change (({5, 7} : Finset (Fin 8)).filter ((6 : Fin 8) ≤ ·)).card + 1 < C.card
            rw [show (({5, 7} : Finset (Fin 8)).filter ((6 : Fin 8) ≤ ·)).card = 1 by decide]
            omega)
      have h6_le : (C.filter ((6 : Fin 8) ≤ ·)).card ≤ 1 :=
        (card_filter_le_of_galeLe hgle hc0_lt6).trans (by decide)
      have hsub : ∀ x ∈ C, 4 ≤ x.val := fun x hx ↦ by
        have := Fin.le_def.mp (Finset.min'_le C x hx); omega
      by_cases h6 : (6 : Fin 8) ∈ C
      · have h7 : (7 : Fin 8) ∉ C := fun h7 ↦ by
          have hsub67 : ({6, 7} : Finset (Fin 8)) ⊆ C.filter ((6 : Fin 8) ≤ ·) :=
            Finset.insert_subset (Finset.mem_filter.mpr ⟨h6, by decide⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h7, by decide⟩))
          have hcard2 := (Finset.card_le_card hsub67).trans h6_le
          rw [Finset.card_pair (by decide)] at hcard2; omega
        exact Or.inl (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          have := hsub x hx; have := x.isLt
          have hne7 : x.val ≠ 7 := fun h ↦ h7 (by convert hx; exact Fin.ext h.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
          (by rw [hc3]; decide))
      · exact Or.inr (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          have := hsub x hx; have := x.isLt
          have hne6 : x.val ≠ 6 := fun h ↦ h6 (by convert hx; exact Fin.ext h.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
          (by rw [hc3]; decide))
    · rintro (rfl | rfl) <;> exact ⟨by decide, (hcirc_iff _).mpr
        ⟨⟨4, by simp⟩, 2, by decide, by decide, fun _ ↦ by decide⟩⟩
  have hc4_eq : {C : Finset (Fin 8) | C.card = 4 ∧ M.IsCircuit (C : Set (Fin 8))} =
      ({{2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 4, 7}, {2, 3, 5, 6},
        {2, 3, 5, 7}} : Set (Finset (Fin 8))) := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hc4, hC⟩; obtain ⟨hCne, i, hcard, hgle, hprev⟩ := (hcirc_iff C).mp hC
      have hi1 : i = 1 := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi1] at hgle
      have hmin : 1 < (C.min' hCne).val := by simpa [hi1] using hprev (by rw [hi1]; decide)
      have hc0_lt4 : C.min' hCne < 4 := min'_lt_of_galeLe_card_filter hgle
        (by change (({3, 5, 7} : Finset (Fin 8)).filter ((4 : Fin 8) ≤ ·)).card + 1 < C.card
            rw [show (({3, 5, 7} : Finset (Fin 8)).filter ((4 : Fin 8) ≤ ·)).card = 2 by decide]
            omega)
      have h4_le : (C.filter ((4 : Fin 8) ≤ ·)).card ≤ 2 :=
        (card_filter_le_of_galeLe hgle hc0_lt4).trans (by decide)
      have h6_le : (C.filter ((6 : Fin 8) ≤ ·)).card ≤ 1 :=
        (card_filter_le_of_galeLe hgle (hc0_lt4.trans (by decide))).trans (by decide)
      have hsub : ∀ x ∈ C, 2 ≤ x.val := fun x hx ↦ by
        have := Fin.le_def.mp (Finset.min'_le C x hx); omega
      have hnot3 : ∀ a b c : Fin 8, a ∈ C → b ∈ C → c ∈ C → 4 ≤ a → 4 ≤ b → 4 ≤ c →
          a ≠ b → a ≠ c → b ≠ c → False := fun a b c ha hb hc ha4 hb4 hc4' hab hac hbc ↦ by
        have hsub3 : ({a, b, c} : Finset (Fin 8)) ⊆ C.filter ((4 : Fin 8) ≤ ·) :=
          Finset.insert_subset (Finset.mem_filter.mpr ⟨ha, ha4⟩)
            (Finset.insert_subset (Finset.mem_filter.mpr ⟨hb, hb4⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hc, hc4'⟩)))
        have hle := (Finset.card_le_card hsub3).trans h4_le
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at hle
        omega
      by_cases h4 : (4 : Fin 8) ∈ C
      · by_cases h5 : (5 : Fin 8) ∈ C
        · have h6 : (6 : Fin 8) ∉ C := fun h6 ↦ hnot3 4 5 6 h4 h5 h6 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
          have h7 : (7 : Fin 8) ∉ C := fun h7 ↦ hnot3 4 5 7 h4 h5 h7 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
          exact Or.inl (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
            have := hsub x hx; have := x.isLt
            have : x.val ≠ 6 := fun h ↦ h6 (by convert hx; exact Fin.ext h.symm)
            have : x.val ≠ 7 := fun h ↦ h7 (by convert hx; exact Fin.ext h.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
            (by rw [hc4]; decide))
        · by_cases h6 : (6 : Fin 8) ∈ C
          · have h7 : (7 : Fin 8) ∉ C := fun h7 ↦ hnot3 4 6 7 h4 h6 h7 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)
            exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
              have := hsub x hx; have := x.isLt
              have : x.val ≠ 5 := fun h ↦ h5 (by convert hx; exact Fin.ext h.symm)
              have : x.val ≠ 7 := fun h ↦ h7 (by convert hx; exact Fin.ext h.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
              (by rw [hc4]; decide)))
          · exact Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
              have := hsub x hx; have := x.isLt
              have : x.val ≠ 5 := fun h ↦ h5 (by convert hx; exact Fin.ext h.symm)
              have : x.val ≠ 6 := fun h ↦ h6 (by convert hx; exact Fin.ext h.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
              (by rw [hc4]; decide))))
      · by_cases h6 : (6 : Fin 8) ∈ C
        · have h7 : (7 : Fin 8) ∉ C := fun h7 ↦ by
            have hsub67 : ({6, 7} : Finset (Fin 8)) ⊆ C.filter ((6 : Fin 8) ≤ ·) :=
              Finset.insert_subset (Finset.mem_filter.mpr ⟨h6, by decide⟩)
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨h7, by decide⟩))
            have hcard2 := (Finset.card_le_card hsub67).trans h6_le
            rw [Finset.card_pair (by decide)] at hcard2; omega
          exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
            have := hsub x hx; have := x.isLt
            have : x.val ≠ 4 := fun h ↦ h4 (by convert hx; exact Fin.ext h.symm)
            have : x.val ≠ 7 := fun h ↦ h7 (by convert hx; exact Fin.ext h.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
            (by rw [hc4]; decide)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
            have := hsub x hx; have := x.isLt
            have : x.val ≠ 4 := fun h ↦ h4 (by convert hx; exact Fin.ext h.symm)
            have : x.val ≠ 6 := fun h ↦ h6 (by convert hx; exact Fin.ext h.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
            (by rw [hc4]; decide)))))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, (hcirc_iff _).mpr
        ⟨⟨2, by simp⟩, 1, by decide, by decide, fun _ ↦ by decide⟩⟩
  have h5_iff : ∀ C : Finset (Fin 8), (C.card = 5 ∧ M.IsCircuit (C : Set (Fin 8))) ↔
      ∃ a b c : Fin 8, 2 ≤ a.val ∧ a.val ≤ 3 ∧ a < b ∧ b.val ≤ 5 ∧ b < c ∧
        C = {0, 1, a, b, c} := by
    intro C; constructor
    · rintro ⟨hc5, hcirc⟩; obtain ⟨hCne, i, hcard, hgle, _⟩ := (hcirc_iff C).mp hcirc
      have hi0 : i = 0 := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi0] at hgle
      have hc0_lt2 : C.min' hCne < 2 := min'_lt_of_galeLe_card_filter hgle
        (by change (({1, 3, 5, 7} : Finset (Fin 8)).filter ((2 : Fin 8) ≤ ·)).card + 1 < C.card
            rw [show (({1, 3, 5, 7} : Finset (Fin 8)).filter ((2 : Fin 8) ≤ ·)).card = 3 by decide]
            omega)
      have h2_le : (C.filter ((2 : Fin 8) ≤ ·)).card ≤ 3 :=
        (card_filter_le_of_galeLe hgle hc0_lt2).trans (by decide)
      have h4_le : (C.filter ((4 : Fin 8) ≤ ·)).card ≤ 2 :=
        (card_filter_le_of_galeLe hgle (hc0_lt2.trans (by decide))).trans (by decide)
      have h6_le : (C.filter ((6 : Fin 8) ≤ ·)).card ≤ 1 :=
        (card_filter_le_of_galeLe hgle (hc0_lt2.trans (by decide))).trans (by decide)
      let D := C.filter ((2 : Fin 8) ≤ ·)
      have hC_split : C = (C \ D) ∪ D :=
        (Finset.sdiff_union_of_subset (Finset.filter_subset _ _)).symm
      have hCD_card : (C \ D).card ≤ 2 := (Finset.card_le_card (t := ({0, 1} : Finset (Fin 8)))
        fun x hx ↦ by
          simp only [Finset.mem_sdiff, D, Finset.mem_filter, not_and, not_le] at hx
          have hlt := hx.2 hx.1
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change x.val < 2 at hlt; omega).trans (by decide)
      have hD_card : D.card = 3 := by
        have hsum := Finset.card_sdiff_add_card_inter C D
        have hinter : C ∩ D = D := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        have hD_le : D.card ≤ 3 := h2_le
        rw [hinter, hc5] at hsum; omega
      have hCD_eq : C \ D = {0, 1} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · simp only [Finset.mem_sdiff, D, Finset.mem_filter, not_and, not_le] at hx
          have hlt : x.val < 2 := hx.2 hx.1
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        · have hsum := Finset.card_sdiff_add_card_inter C D
          have hinter : C ∩ D = D := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
          rw [hinter, hD_card, hc5] at hsum
          rw [Finset.card_pair (by decide)]; omega
      let f := D.orderEmbOfFin hD_card
      have ha2 : 2 ≤ (f 0).val := Fin.le_def.mp
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem D hD_card 0)).2
      have ha3 : (f 0).val ≤ 3 := by
        by_contra hlt; push Not at hlt
        have hsub4 : D ⊆ C.filter ((4 : Fin 8) ≤ ·) := fun y hy ↦ by
          obtain ⟨k, _, rfl⟩ :=
            Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ D hD_card).symm ▸ hy)
          have hkm := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem D hD_card k)
          have hle0 := Fin.le_def.mp (f.monotone (Fin.zero_le k))
          have hlt' : 3 < (D.orderEmbOfFin hD_card 0).val := hlt
          exact Finset.mem_filter.mpr ⟨hkm.1, Fin.le_def.mpr (by dsimp [f] at hle0; omega)⟩
        have := (Finset.card_le_card hsub4).trans h4_le; omega
      have hb5 : (f 1).val ≤ 5 := by
        by_contra hlt; push Not at hlt
        have h12 : (f 1).val < (f 2).val :=
          Fin.lt_def.mp (f.strictMono (by decide : (1 : Fin 3) < 2))
        have hlt' : 5 < (f 1).val := hlt
        have hf1 : 6 ≤ (D.orderEmbOfFin hD_card 1).val := by dsimp [f] at hlt'; omega
        have hf2 : 6 ≤ (D.orderEmbOfFin hD_card 2).val := by dsimp [f] at hlt' h12; omega
        have hsub6 : {f 1, f 2} ⊆ C.filter ((6 : Fin 8) ≤ ·) := Finset.insert_subset
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem D hD_card 1)).1,
            Fin.le_def.mpr hf1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem D hD_card 2)).1,
              Fin.le_def.mpr hf2⟩))
        have hne12 : f 1 ≠ f 2 := (f.strictMono (by decide : (1 : Fin 3) < 2)).ne
        have := (Finset.card_le_card hsub6).trans h6_le
        rw [Finset.card_pair hne12] at this; omega
      refine ⟨f 0, f 1, f 2, ha2, ha3, f.strictMono (by decide), hb5, f.strictMono (by decide), ?_⟩
      rw [hC_split, hCD_eq, ← Finset.image_orderEmbOfFin_univ D hD_card]
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ((rfl | rfl) | ⟨k, rfl⟩)
        · simp
        · simp
        · fin_cases k <;> simp [f]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl),
          Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩]
    · rintro ⟨a, b, c, ha2, ha3, hab, hb5, hbc, rfl⟩
      have hab' := Fin.lt_def.mp hab; have hbc' := Fin.lt_def.mp hbc
      have h1a : (1 : Fin 8) < a := Fin.lt_def.mpr (by change 1 < a.val; omega)
      have ha_ne : a ∉ ({b, c} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact fun h ↦ by rcases h with h | h <;> omega
      have h1_not : (1 : Fin 8) ∉ ({a, b, c} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_one]
        omega
      have h0_not : (0 : Fin 8) ∉ ({1, a, b, c} : Finset (Fin 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      have hc3 : ({1, a, b} : Finset (Fin 8)).card = 3 := by
        have h1ab : (1 : Fin 8) ∉ ({a, b} : Finset (Fin 8)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_one]
          omega
        rw [Finset.card_insert_of_notMem h1ab, Finset.card_pair hab.ne]
      have hc4' : ({1, a, b, c} : Finset (Fin 8)).card = 4 := by
        rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem ha_ne,
          Finset.card_pair hbc.ne]
      have hc5 : ({0, 1, a, b, c} : Finset (Fin 8)).card = 5 := by
        rw [Finset.card_insert_of_notMem h0_not, hc4']
      have hmin0 : ({0, 1, a, b, c} : Finset (Fin 8)).min' (Finset.insert_nonempty 0 _) = 0 :=
        le_antisymm (Finset.min'_le _ 0 (by simp)) (Fin.zero_le _)
      have herase : ({0, 1, a, b, c} : Finset (Fin 8)).erase 0 = {1, a, b, c} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx0, hx⟩ ↦ hx.resolve_left hx0, by
          rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, by simp⟩ <;>
            intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega⟩
      have hgle : ({1, a, b, c} : Finset (Fin 8)).GaleLe {1, 3, 5, 7} := by
        rw [Finset.galeLe_iff_card_filter_le_mem]
        refine ⟨by rw [hc4']; decide, fun x hx ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (by decide : (({1, 3, 5, 7} : Finset (Fin 8)).filter (· ≤ 1)).card ≤ 1).trans
            (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by simp, le_rfl⟩⟩)
        · refine (by decide : (({1, 3, 5, 7} : Finset (Fin 8)).filter (· ≤ 3)).card ≤ 2).trans ?_
          rw [← Finset.card_pair h1a.ne]
          exact Finset.card_le_card (Finset.insert_subset
            (Finset.mem_filter.mpr ⟨by simp, by decide⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
              ⟨by simp, Fin.le_def.mpr ha3⟩)))
        · refine (by decide : (({1, 3, 5, 7} : Finset (Fin 8)).filter (· ≤ 5)).card ≤ 3).trans ?_
          have hsub : {1, a, b} ⊆ ({1, a, b, c} : Finset (Fin 8)).filter (· ≤ 5) :=
            Finset.insert_subset (Finset.mem_filter.mpr ⟨by simp, by decide⟩)
              (Finset.insert_subset (Finset.mem_filter.mpr ⟨by simp, Fin.le_def.mpr (by omega)⟩)
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
                  ⟨by simp, Fin.le_def.mpr hb5⟩)))
          exact hc3 ▸ Finset.card_le_card hsub
        · refine (by decide : (({1, 3, 5, 7} : Finset (Fin 8)).filter (· ≤ 7)).card ≤ 4).trans ?_
          have hsub : {1, a, b, c} ⊆ ({1, a, b, c} : Finset (Fin 8)).filter (· ≤ 7) := fun y hy ↦
            Finset.mem_filter.mpr ⟨hy, Fin.le_def.mpr (by have := y.isLt; omega)⟩
          exact hc4' ▸ Finset.card_le_card hsub
      exact ⟨hc5, (hcirc_iff _).mpr ⟨Finset.insert_nonempty 0 _, 0, hc5,
        by rw [hmin0, herase]; exact hgle, fun h0 ↦ (Nat.lt_irrefl 0 h0).elim⟩⟩
  exact ⟨hbound, hc2_eq, hc3_eq, hc4_eq, h5_iff⟩

end Papers.arxiv_2408_07810

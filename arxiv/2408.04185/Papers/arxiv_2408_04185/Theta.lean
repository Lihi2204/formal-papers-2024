module

/- Source paper attribution (adapted work):
   Adapted from: Kaimei Huang, Zhicong Lin, and Sherry H. F. Yan,
   "On a conjecture concerning the r-Euler-Mahonian statistic on permutations",
   arXiv:2408.04185 (https://arxiv.org/abs/2408.04185) and J. Combin. Theory Ser. A
   213 (2025), 106008 (https://doi.org/10.1016/j.jcta.2025.106008).
   Copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2408_04185.RDenLabel

/-!
# Section 3 (Part 2): $r$-Level Value Shift and Lemma `\ref{lemtheta}`

This module develops the common `Step 1` value shift of $\alpha_{r,n}$ and $\beta_{r,n}$ and
proves Lemma `\ref{lemtheta}` from Section 3 of `main.tex`:

1. **Common $r$-level shift (`Step 1` of $\alpha_{r,n}$ and $\beta_{r,n}$)**:
   `rMinExcl`, `rShiftVal`, and `rShift`, establishing
   injectivity, omitted-value characterization, order preservation on $r$-level excedance and
   non-$r$-level excedance places, and exceedance thresholds.
2. **Properties of $\phi_n$ at $x \ge r$ or $c = 0$ (Lemma `\ref{lemtheta}`)**:
   `rExcedanceCount_hanMap_of_ge`, `rDenert_hanMap_of_ge`, and
   `hanMap_not_mem_rGrandeFixedCompl_of_ge`.

## Main declarations

- `rMinExcl`, `rShiftVal`, `rShift`,
  `rShift_injective`, `rShift_ne_rMinExcl`,
  `rShift_mem_range_of_ne`, `rShift_mem_image_erase`,
  `rShift_lt_rShift_iff_of_mem`, `rShift_lt_rShift_iff_of_notMem`,
  `succ_lt_rShift_iff_mem_of_le`.
- `rExcedanceCount_hanMap_of_ge`, `rDenert_hanMap_of_ge`,
  `hanMap_not_mem_rGrandeFixedCompl_of_ge`.

## Source correspondence

- `main.tex` (Section 3, lines 443, 576, and 726–798):
  - Step 1 shift of $\alpha_{r,n}$ and $\beta_{r,n}$: `rMinExcl`, `rShiftVal`, `rShift`.
  - Lemma `\ref{lemtheta}` (lines 732–798): `rExcedanceCount_hanMap_of_ge`,
    `rDenert_hanMap_of_ge`, `hanMap_not_mem_rGrandeFixedCompl_of_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section RShift

variable {m : ℕ}

/-- The smallest element of `{e.castSucc | e ∈ (rExcedanceLetters π) r} ∪ {Fin.last m}`, i.e.
$e_1$ when $\mathrm{Excl}_r(\pi) \neq \emptyset$ and $n$ when $\mathrm{Excl}_r(\pi) = \emptyset$. -/
def rMinExcl (π : Perm (Fin m)) (r : ℕ) : Fin (m + 1) :=
  (insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb)).min'
    (Finset.insert_nonempty _ _)

theorem rMinExcl_def (π : Perm (Fin m)) (r : ℕ) :
    (rMinExcl π) r =
      (insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb)).min'
        (Finset.insert_nonempty _ _) :=
  rfl

theorem rMinExcl_mem_insert (π : Perm (Fin m)) (r : ℕ) :
    (rMinExcl π) r ∈ insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb) :=
  Finset.min'_mem _ _

theorem rMinExcl_le_of_mem {π : Perm (Fin m)} {r : ℕ} {v : Fin m}
    (hv : v ∈ (rExcedanceLetters π) r) : (rMinExcl π) r ≤ v.castSucc :=
  Finset.min'_le _ v.castSucc (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hv, rfl⟩))

theorem le_rMinExcl_add_one (π : Perm (Fin m)) {r : ℕ} (hrm : r ≤ m + 1) :
    r ≤ ((rMinExcl π) r : ℕ) + 1 := by
  have hmem := (rMinExcl_mem_insert π) r
  rcases Finset.mem_insert.mp hmem with hlast | himg
  · rw [hlast, Fin.val_last]; exact hrm
  · obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp himg
    rw [← hv_eq, Fin.coe_castSuccEmb, Fin.val_castSucc]
    exact le_of_mem_rExcedanceLetters hv

/-- Value-level $r$-level shift (`Step 1` of $\alpha_{r,n}$ and $\beta_{r,n}$): replaces each
$e_j \in E$ by the next larger element of `insert (Fin.last m) (E.image Fin.castSuccEmb)`, and
leaves all `v ∉ E` as `v.castSucc`. -/
def rShiftVal (E : Finset (Fin m)) (v : Fin m) : Fin (m + 1) :=
  if v ∈ E then
    (insert (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·))).min'
      (Finset.insert_nonempty _ _)
  else
    v.castSucc

theorem rShiftVal_def (E : Finset (Fin m)) (v : Fin m) :
    rShiftVal E v =
      if v ∈ E then
        (insert (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·))).min'
          (Finset.insert_nonempty _ _)
      else v.castSucc :=
  rfl

theorem castSucc_lt_rShiftVal_of_mem {E : Finset (Fin m)} {v : Fin m} (hv : v ∈ E) :
    v.castSucc < rShiftVal E v := by
  rw [rShiftVal_def, ite_eq_left hv]
  have hmem := Finset.min'_mem _
    (Finset.insert_nonempty (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·)))
  rcases Finset.mem_insert.mp hmem with hlast | hfilt
  · rw [hlast]; exact Fin.castSucc_lt_last v
  · exact (Finset.mem_filter.mp hfilt).2

theorem rShiftVal_mem_insert {E : Finset (Fin m)} {v : Fin m} (hv : v ∈ E) :
    rShiftVal E v ∈ insert (Fin.last m) (E.image Fin.castSuccEmb) := by
  rw [rShiftVal_def, ite_eq_left hv]
  have hmem := Finset.min'_mem _
    (Finset.insert_nonempty (Fin.last m) ((E.image Fin.castSuccEmb).filter (v.castSucc < ·)))
  rcases Finset.mem_insert.mp hmem with hlast | hfilt
  · rw [hlast]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hfilt).1

theorem rShiftVal_le_of_lt {E : Finset (Fin m)} {v w : Fin m} (hv : v ∈ E) (hw : w ∈ E)
    (hvw : v < w) : rShiftVal E v ≤ w.castSucc := by
  rw [rShiftVal_def, ite_eq_left hv]
  exact Finset.min'_le _ w.castSucc (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hvw⟩))

theorem rShiftVal_injective (E : Finset (Fin m)) : Function.Injective (rShiftVal E) := by
  intro v₁ v₂ h
  by_cases h1 : v₁ ∈ E <;> by_cases h2 : v₂ ∈ E
  · rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · exact absurd h ((rShiftVal_le_of_lt h1 h2 hlt).trans_lt
        (castSucc_lt_rShiftVal_of_mem h2)).ne
    · rfl
    · exact absurd h ((castSucc_lt_rShiftVal_of_mem h1).trans_le'
        (rShiftVal_le_of_lt h2 h1 hgt)).ne'
  · have hmem := rShiftVal_mem_insert h1
    rw [h, rShiftVal_def, ite_eq_right h2] at hmem
    rcases Finset.mem_insert.mp hmem with hlast | himg
    · exact absurd hlast (Fin.castSucc_ne_last v₂)
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp himg
      exact absurd ((Fin.castSucc_inj.mp hwe) ▸ hw) h2
  · have hmem := rShiftVal_mem_insert h2
    rw [← h, rShiftVal_def, ite_eq_right h1] at hmem
    rcases Finset.mem_insert.mp hmem with hlast | himg
    · exact absurd hlast (Fin.castSucc_ne_last v₁)
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp himg
      exact absurd ((Fin.castSucc_inj.mp hwe) ▸ hw) h1
  · rw [rShiftVal_def, ite_eq_right h1, rShiftVal_def, ite_eq_right h2] at h
    exact Fin.castSucc_inj.mp h

theorem rShiftVal_strictMono_on {E : Finset (Fin m)} {v₁ v₂ : Fin m}
    (hv₁ : v₁ ∈ E) (hv₂ : v₂ ∈ E) (h12 : v₁ < v₂) : rShiftVal E v₁ < rShiftVal E v₂ :=
  (rShiftVal_le_of_lt hv₁ hv₂ h12).trans_lt (castSucc_lt_rShiftVal_of_mem hv₂)

/-- `Step 1` of $\alpha_{r,n}$ and $\beta_{r,n}$: maps `π : Perm (Fin m)` to the injective word
`(rShift π) r : Fin m → Fin (m + 1)` obtained by replacing each $e_j \in \mathrm{Excl}_r(\pi)$ by
$e_{j+1}$ ($e_{s+1} = n$). -/
def rShift (π : Perm (Fin m)) (r : ℕ) (k : Fin m) : Fin (m + 1) :=
  rShiftVal ((rExcedanceLetters π) r) (π k)

theorem rShift_def (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    (rShift π) r k = rShiftVal ((rExcedanceLetters π) r) (π k) :=
  rfl

theorem apply_mem_rExcedanceLetters_iff (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    π k ∈ (rExcedanceLetters π) r ↔ k ∈ (rExcedancePlaces π) r := by
  rw [mem_rExcedanceLetters_iff, mem_rExcedancePlaces_iff, Equiv.symm_apply_apply]

theorem rShift_injective (π : Perm (Fin m)) (r : ℕ) : Function.Injective ((rShift π) r) :=
  (rShiftVal_injective ((rExcedanceLetters π) r)).comp π.injective

theorem rShift_of_notMem {π : Perm (Fin m)} {r : ℕ} {k : Fin m}
    (hk : k ∉ (rExcedancePlaces π) r) : (rShift π) r k = (π k).castSucc := by
  rw [rShift_def, rShiftVal_def,
    ite_eq_right (fun h ↦ hk ((apply_mem_rExcedanceLetters_iff π r k).mp h))]

theorem castSucc_lt_rShift_of_mem {π : Perm (Fin m)} {r : ℕ} {k : Fin m}
    (hk : k ∈ (rExcedancePlaces π) r) : (π k).castSucc < (rShift π) r k :=
  castSucc_lt_rShiftVal_of_mem ((apply_mem_rExcedanceLetters_iff π r k).mpr hk)

theorem castSucc_le_rShift (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    (π k).castSucc ≤ (rShift π) r k := by
  by_cases hk : k ∈ (rExcedancePlaces π) r
  · exact (castSucc_lt_rShift_of_mem hk).le
  · rw [rShift_of_notMem hk]

theorem rMinExcl_lt_rShift_of_mem {π : Perm (Fin m)} {r : ℕ} {k : Fin m}
    (hk : k ∈ (rExcedancePlaces π) r) : (rMinExcl π) r < (rShift π) r k :=
  (rMinExcl_le_of_mem ((apply_mem_rExcedanceLetters_iff π r k).mpr hk)).trans_lt
    (castSucc_lt_rShift_of_mem hk)

theorem rShift_ne_rMinExcl (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    (rShift π) r k ≠ (rMinExcl π) r := by
  by_cases hk : k ∈ (rExcedancePlaces π) r
  · exact (rMinExcl_lt_rShift_of_mem hk).ne'
  · rw [rShift_of_notMem hk]
    intro heq
    have hmem := (rMinExcl_mem_insert π) r
    rw [← heq] at hmem
    rcases Finset.mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last (π k) hlast
    · obtain ⟨w, hw, hwk⟩ := Finset.mem_image.mp himg
      exact hk ((apply_mem_rExcedanceLetters_iff π r k).mp ((Fin.castSucc_inj.mp hwk) ▸ hw))

theorem rShift_mem_range_of_ne (π : Perm (Fin m)) (r : ℕ) {u : Fin (m + 1)}
    (hu : u ≠ (rMinExcl π) r) : ∃ k : Fin m, (rShift π) r k = u := by
  let S : Finset (Fin (m + 1)) := Finset.univ.image ((rShift π) r)
  have hS_sub : S ⊆ Finset.univ.erase ((rMinExcl π) r) := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨(rShift_ne_rMinExcl π) r k, Finset.mem_univ _⟩
  have hS_card : S.card = (Finset.univ.erase ((rMinExcl π) r)).card := by
    rw [Finset.card_image_of_injective _ ((rShift_injective π) r), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have hS_eq : S = Finset.univ.erase ((rMinExcl π) r) :=
    Finset.eq_of_subset_of_card_le hS_sub hS_card.ge
  have huS : u ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp huS
  exact ⟨k, hk⟩

theorem rShift_mem_image_erase (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    (rShift π) r k ∈
        (insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb)).erase
          ((rMinExcl π) r) ↔
      k ∈ (rExcedancePlaces π) r := by
  constructor
  · intro h
    by_contra hk
    rw [rShift_of_notMem hk] at h
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp h).2 with hlast | himg
    · exact Fin.castSucc_ne_last (π k) hlast
    · obtain ⟨w, hw, hwk⟩ := Finset.mem_image.mp himg
      exact hk ((apply_mem_rExcedanceLetters_iff π r k).mp ((Fin.castSucc_inj.mp hwk) ▸ hw))
  · intro hk
    exact Finset.mem_erase.mpr
      ⟨(rMinExcl_lt_rShift_of_mem hk).ne',
        rShiftVal_mem_insert ((apply_mem_rExcedanceLetters_iff π r k).mpr hk)⟩

theorem rShift_lt_rShift_iff_of_mem (π : Perm (Fin m)) (r : ℕ) {k₁ k₂ : Fin m}
    (hk₁ : k₁ ∈ (rExcedancePlaces π) r) (hk₂ : k₂ ∈ (rExcedancePlaces π) r) :
    (rShift π) r k₁ < (rShift π) r k₂ ↔ π k₁ < π k₂ := by
  have hv₁ : π k₁ ∈ (rExcedanceLetters π) r := (apply_mem_rExcedanceLetters_iff π r k₁).mpr hk₁
  have hv₂ : π k₂ ∈ (rExcedanceLetters π) r := (apply_mem_rExcedanceLetters_iff π r k₂).mpr hk₂
  constructor
  · intro hlt
    rcases lt_trichotomy (π k₁) (π k₂) with h | h | h
    · exact h
    · rw [rShift_def, rShift_def, h] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact absurd (rShiftVal_strictMono_on hv₂ hv₁ h) (asymm hlt)
  · exact fun hlt ↦ rShiftVal_strictMono_on hv₁ hv₂ hlt

theorem rShift_lt_rShift_iff_of_notMem (π : Perm (Fin m)) (r : ℕ) {k₁ k₂ : Fin m}
    (hk₁ : k₁ ∉ (rExcedancePlaces π) r) (hk₂ : k₂ ∉ (rExcedancePlaces π) r) :
    (rShift π) r k₁ < (rShift π) r k₂ ↔ π k₁ < π k₂ := by
  rw [rShift_of_notMem hk₁, rShift_of_notMem hk₂, Fin.castSucc_lt_castSucc_iff]

theorem le_rShift_iff (π : Perm (Fin m)) (r : ℕ) (k : Fin m) :
    r ≤ ((rShift π) r k : ℕ) + 1 ↔ r ≤ (π k : ℕ) + 1 := by
  by_cases hk : k ∈ (rExcedancePlaces π) r
  · have h1 : r ≤ (π k : ℕ) + 1 := (mem_rExcedancePlaces_iff π r k).mp hk |>.2
    have h2 : (π k : ℕ) < ((rShift π) r k : ℕ) := castSucc_lt_rShift_of_mem hk
    exact iff_of_true (by omega) h1
  · rw [rShift_of_notMem hk, Fin.val_castSucc]

theorem succ_lt_rShift_iff_mem_of_le (π : Perm (Fin m)) {r : ℕ} {k : Fin m}
    (hk : r ≤ (k : ℕ) + 1) :
    k.succ < (rShift π) r k ↔ k ∈ (rExcedancePlaces π) r := by
  constructor
  · intro hlt
    by_contra hnot
    rw [rShift_of_notMem hnot] at hlt
    have hklt : k < π k := by
      have : (k : ℕ) + 1 < (π k : ℕ) := hlt
      exact Fin.lt_def.mpr (by omega)
    exact hnot ((mem_rExcedancePlaces_iff π r k).mpr ⟨hklt, by omega⟩)
  · intro hmem
    have hklt : k < π k := (mem_rExcedancePlaces_iff π r k).mp hmem |>.1
    have h1 : k.succ ≤ (π k).castSucc := Fin.succ_le_castSucc_iff.mpr hklt
    exact h1.trans_lt (castSucc_lt_rShift_of_mem hmem)

end RShift

section LemmaTheta

variable {m : ℕ}

private lemma card_inversions_union {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) {A B : Finset α} (hdisj : _root_.Disjoint A B) :
    ((A ∪ B).inversions f).card =
      (A.inversions f).card + (B.inversions f).card +
        ((A ×ˢ B).filter fun q : α × α ↦ q.1 < q.2 ∧ f q.2 < f q.1).card +
        ((B ×ˢ A).filter fun q : α × α ↦ q.1 < q.2 ∧ f q.2 < f q.1).card := by
  let S1 := A.inversions f
  let S2 := B.inversions f
  let S3 := (A ×ˢ B).filter fun q : α × α ↦ q.1 < q.2 ∧ f q.2 < f q.1
  let S4 := (B ×ˢ A).filter fun q : α × α ↦ q.1 < q.2 ∧ f q.2 < f q.1
  have hun : (A ∪ B).inversions f = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_inversions, Finset.mem_filter, Finset.mem_product,
      S1, S2, S3, S4]
    constructor
    · rintro ⟨ha | ha, hb | hb, hab, hfab⟩
      · exact Or.inl (Or.inl (Or.inl ⟨ha, hb, hab, hfab⟩))
      · exact Or.inl (Or.inr ⟨⟨ha, hb⟩, hab, hfab⟩)
      · exact Or.inr ⟨⟨ha, hb⟩, hab, hfab⟩
      · exact Or.inl (Or.inl (Or.inr ⟨ha, hb, hab, hfab⟩))
    · rintro (((⟨ha, hb, hab, hfab⟩ | ⟨ha, hb, hab, hfab⟩) | ⟨⟨ha, hb⟩, hab, hfab⟩) |
        ⟨⟨ha, hb⟩, hab, hfab⟩)
      · exact ⟨Or.inl ha, Or.inl hb, hab, hfab⟩
      · exact ⟨Or.inr ha, Or.inr hb, hab, hfab⟩
      · exact ⟨Or.inl ha, Or.inr hb, hab, hfab⟩
      · exact ⟨Or.inr ha, Or.inl hb, hab, hfab⟩
  have h12 : _root_.Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inversions.mp hp1).1
      (Finset.mem_inversions.mp hp2).1
  have h123 : _root_.Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    have hA : p.1 ∈ A := (Finset.mem_filter.mp hp3).1 |> Finset.mem_product.mp |>.1
    have hB : p.2 ∈ B := (Finset.mem_filter.mp hp3).1 |> Finset.mem_product.mp |>.2
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_inversions.mp hp1).2.1 hB
    · exact Finset.disjoint_left.mp hdisj hA (Finset.mem_inversions.mp hp2).1
  have h1234 : _root_.Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro p hp123 hp4
    have hB : p.1 ∈ B := (Finset.mem_filter.mp hp4).1 |> Finset.mem_product.mp |>.1
    have hA : p.2 ∈ A := (Finset.mem_filter.mp hp4).1 |> Finset.mem_product.mp |>.2
    rcases Finset.mem_union.mp hp123 with hp12 | hp3
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_inversions.mp hp1).1 hB
      · exact Finset.disjoint_left.mp hdisj hA (Finset.mem_inversions.mp hp2).2.1
    · have hA1 : p.1 ∈ A := (Finset.mem_filter.mp hp3).1 |> Finset.mem_product.mp |>.1
      exact Finset.disjoint_left.mp hdisj hA1 hB
  rw [hun, Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
    Finset.card_union_of_disjoint h12]

private lemma rExcedanceSet_hanInsertAt_last (π : Perm (Fin m)) (r : ℕ) :
    (rExcedanceSet (hanInsertAt π (Fin.last m))) r = ((rExcedanceSet π) r).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp
  · simp only [mem_rExcedanceSet_iff, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
      exists_eq_right, hanInsertAt_last_apply_castSucc, Fin.castSucc_lt_castSucc_iff,
      Fin.val_castSucc]

private lemma rDenert_hanInsertAt_last (π : Perm (Fin m)) (r : ℕ) :
    (rDenert (hanInsertAt π (Fin.last m))) r = (rDenert π) r := by
  let τ := hanInsertAt π (Fin.last m)
  have hexc : (rExcedancePlaces τ) r = ((rExcedancePlaces π) r).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [τ]
    · simp only [mem_rExcedancePlaces_iff, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, τ, hanInsertAt_last_apply_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
  have hnexc : (rNonExcedancePlaces τ) r =
      insert (Fin.last m) (((rNonExcedancePlaces π) r).map Fin.castSuccEmb) := by
    ext i
    simp only [rNonExcedancePlaces_def, Finset.mem_compl, Finset.mem_insert, hexc]
    refine Fin.lastCases (by simp) (fun k ↦ ?_) i
    simp [Fin.castSucc_ne_last]
  have h1 : ((((rNonExcedancePlaces π) r).map Fin.castSuccEmb).filter fun b ↦
      b < Fin.last m ∧ τ (Fin.last m) < τ b) = ∅ := by
    ext b; simp [τ, not_lt_of_ge (Fin.le_last _)]
  have h2 : ((((rNonExcedancePlaces π) r).map Fin.castSuccEmb).filter fun b ↦
      Fin.last m < b ∧ τ b < τ (Fin.last m)) = ∅ := by
    ext b; simp [not_lt_of_ge (Fin.le_last _)]
  have hinv_map : ∀ S : Finset (Fin m),
      ((S.map Fin.castSuccEmb).inversions τ).card = (S.inversions π).card := by
    intro S
    symm
    refine Finset.card_bij (fun q _ ↦ (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_
    · rintro ⟨ia, ib⟩ hq
      rw [Finset.mem_inversions] at hq ⊢
      refine ⟨Finset.mem_map.mpr ⟨ia, hq.1, rfl⟩, Finset.mem_map.mpr ⟨ib, hq.2.1, rfl⟩,
        Fin.castSucc_lt_castSucc_iff.mpr hq.2.2.1, ?_⟩
      simpa [τ, hanInsertAt_last_apply_castSucc, Fin.castSucc_lt_castSucc_iff] using hq.2.2.2
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_inversions] at huv
      obtain ⟨ia, hia, rfl⟩ := Finset.mem_map.mp huv.1
      obtain ⟨ib, hib, rfl⟩ := Finset.mem_map.mp huv.2.1
      refine ⟨(ia, ib), ?_, rfl⟩
      rw [Finset.mem_inversions]
      have hτ := huv.2.2.2
      simp only [Fin.castSuccEmb_apply, τ, hanInsertAt_last_apply_castSucc,
        Fin.castSucc_lt_castSucc_iff] at hτ
      exact ⟨hia, hib, Fin.castSucc_lt_castSucc_iff.mp huv.2.2.1, hτ⟩
  rw [rDenert_def, rDenert_def, hexc, hnexc, Finset.sum_map,
    Finset.card_inversions_insert _ (by simp [Fin.castSucc_ne_last]), h1, h2, Finset.card_empty,
    add_zero, add_zero, hinv_map, hinv_map]
  rfl

private lemma rExcedanceSet_hanInsertAt_castSucc_of_le (π : Perm (Fin m)) {r : ℕ} {x : Fin m}
    (hx : r ≤ (x : ℕ) + 1) :
    (rExcedanceSet (hanInsertAt π x.castSucc)) r =
      if x.castSucc < hanInsertionLetter π x.castSucc then
        insert x.castSucc (((rExcedanceSet π) r).map x.castSucc.succAboveEmb)
      else
        ((rExcedanceSet π) r).map x.castSucc.succAboveEmb := by
  let p := x.castSucc
  have hmem_succAbove : ∀ k : Fin m,
      p.succAbove k ∈ (rExcedanceSet (hanInsertAt π p)) r ↔ k ∈ (rExcedanceSet π) r := by
    intro k
    rw [mem_rExcedanceSet_iff, mem_rExcedanceSet_iff, ← mem_excedanceSet_iff (hanInsertAt π p),
      mem_excedanceSet_hanInsertAt_succAbove, mem_excedanceSet_iff]
    refine and_congr_right fun _ ↦ ?_
    by_cases hkx : k.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt p k hkx, Fin.val_castSucc]
    · have hpk : p ≤ k.castSucc := not_lt.mp hkx
      rw [Fin.succAbove_of_le_castSucc p k hpk, Fin.val_succ]
      have hkx_nat : (x : ℕ) ≤ (k : ℕ) := hpk
      exact iff_of_true (by omega) (by omega)
  have hself : p ∈ (rExcedanceSet (hanInsertAt π p)) r ↔ p < hanInsertionLetter π p := by
    rw [mem_rExcedanceSet_iff, hanInsertAt_apply_same]
    exact and_iff_left hx
  ext i
  induction i using Fin.succAboveCases p with
  | x =>
    by_cases hlt : p < hanInsertionLetter π p
    · rw [ite_eq_left hlt, Finset.mem_insert, eq_self, true_or, iff_true]
      exact hself.mpr hlt
    · rw [ite_eq_right hlt, Finset.mem_map]
      constructor
      · intro hi
        exact absurd (hself.mp hi) hlt
      · rintro ⟨a, _, ha⟩
        exact absurd ha (Fin.succAbove_ne p a)
  | p k =>
    by_cases hlt : p < hanInsertionLetter π p
    · rw [ite_eq_left hlt, Finset.mem_insert, Finset.mem_map, hmem_succAbove k]
      simp only [Fin.coe_succAboveEmb, p]
      exact ⟨fun h ↦ Or.inr ⟨k, h, rfl⟩,
        fun h ↦ h.elim (fun hne ↦ absurd hne (Fin.succAbove_ne _ k))
          (fun ⟨a, ha, hak⟩ ↦ Fin.succAbove_right_injective hak ▸ ha)⟩
    · rw [ite_eq_right hlt, Finset.mem_map, hmem_succAbove k]
      simp only [Fin.coe_succAboveEmb, p]
      exact ⟨fun h ↦ ⟨k, h, rfl⟩, fun ⟨a, ha, hak⟩ ↦ Fin.succAbove_right_injective hak ▸ ha⟩

private lemma rDenert_hanInsertAt_castSucc_add_denert_eq (π : Perm (Fin m)) {r : ℕ} {x : Fin m}
    (hx : r ≤ (x : ℕ) + 1) :
    (rDenert (hanInsertAt π x.castSucc)) r + (denert π) =
      (denert (hanInsertAt π x.castSucc)) + (rDenert π) r := by
  let p := x.castSucc
  let τ := hanInsertAt π p
  let L₁ := π.excedanceSet \ (rExcedancePlaces π) r
  let L₂ := τ.excedanceSet \ (rExcedancePlaces τ) r
  have hL₁_mem : ∀ i : Fin m, i ∈ L₁ ↔ i < π i ∧ (π i : ℕ) + 1 < r := fun i ↦ by
    simp only [L₁, Finset.mem_sdiff, mem_excedanceSet_iff, mem_rExcedancePlaces_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h3⟩ ↦ by omega⟩⟩
  have hL₁_lt : ∀ i ∈ L₁, i < x := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := (hL₁_mem i).mp hi
    exact Fin.lt_def.mpr (by have : (i : ℕ) < (π i : ℕ) := h1; omega)
  have hL₁_val_lt : ∀ i ∈ L₁, (π i).castSucc < p := fun i hi ↦
    Fin.lt_def.mpr (by have h2 := ((hL₁_mem i).mp hi).2; simp only [p, Fin.val_castSucc]; omega)
  have hτ_on_L₁ : ∀ i ∈ L₁, p.succAbove i = i.castSucc ∧ τ i.castSucc = (π i).castSucc := by
    intro i hi
    have hix : i.castSucc < p := Fin.castSucc_lt_castSucc_iff.mpr (hL₁_lt i hi)
    have hsa : p.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt p i hix
    have hnot : ¬ (π i ∈ (rExcedanceLetters π) 1 ∧ p ≤ (π i).castSucc) :=
      fun h ↦ (hL₁_val_lt i hi).not_ge h.2
    refine ⟨hsa, ?_⟩
    rw [← hsa, hanInsertAt_apply_succAbove, hanShift_of_not hnot]
  have hL₂_eq : L₂ = L₁.map Fin.castSuccEmb := by
    ext j
    simp only [L₂, Finset.mem_sdiff, mem_excedanceSet_iff, mem_rExcedancePlaces_iff,
      Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hj_lt, hj_not⟩
      have hτj_lt : (τ j : ℕ) + 1 < r := by omega
      have hjp : j < p := by
        have h1 : (j : ℕ) < (τ j : ℕ) := hj_lt
        have h2 : r ≤ (x : ℕ) + 1 := hx
        exact Fin.lt_def.mpr (by change (j : ℕ) < (x : ℕ); omega)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjp.ne
      have hix : i.castSucc < p := by
        by_contra hnot
        have hpi : p ≤ i.castSucc := not_lt.mp hnot
        have hj_eq : j = i.succ := hi.symm.trans (Fin.succAbove_of_le_castSucc p i hpi)
        have hlt : p < j := by rw [hj_eq]; exact hpi.trans_lt Fin.castSucc_lt_succ
        exact (hlt.trans hjp).false
      have hsa : p.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt p i hix
      have hj_eq : j = i.castSucc := hi.symm.trans hsa
      subst hj_eq
      have hi_exc : i ∈ π.excedanceSet :=
        (mem_excedanceSet_hanInsertAt_succAbove π p i).mp
          (by rw [hsa, mem_excedanceSet_iff]; exact hj_lt)
      have hτi : τ i.castSucc = hanShift π p i := by rw [← hsa, hanInsertAt_apply_succAbove]
      have hpi_lt : (π i).castSucc < p := by
        by_contra hnot
        have hle := (not_lt.mp hnot).trans (castSucc_le_hanShift π p i)
        rw [← hτi] at hle
        have hval : (x : ℕ) ≤ (τ i.castSucc : ℕ) := hle
        omega
      rw [hτi, hanShift_of_not (fun h ↦ hpi_lt.not_ge h.2)] at hτj_lt
      exact ⟨i, (hL₁_mem i).mpr ⟨(mem_excedanceSet_iff π i).mp hi_exc, hτj_lt⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hsa, hτi⟩ := hτ_on_L₁ i hi
      obtain ⟨hi_lt, hi_r⟩ := (hL₁_mem i).mp hi
      rw [hτi, Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
      exact ⟨hi_lt, fun h ↦ by omega⟩
  have hExc₁ : π.excedanceSet = (rExcedancePlaces π) r ∪ L₁ := by
    ext i
    simp only [L₁, Finset.mem_union, Finset.mem_sdiff, mem_excedanceSet_iff,
      mem_rExcedancePlaces_iff]
    tauto
  have hExc₂ : τ.excedanceSet = (rExcedancePlaces τ) r ∪ L₂ := by
    ext j
    simp only [L₂, Finset.mem_union, Finset.mem_sdiff, mem_excedanceSet_iff,
      mem_rExcedancePlaces_iff]
    tauto
  have hNexc₁ : (rNonExcedancePlaces π) r = π.excedanceSetᶜ ∪ L₁ := by
    ext i
    simp only [rNonExcedancePlaces_def, L₁, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff,
      mem_excedanceSet_iff, mem_rExcedancePlaces_iff]
    tauto
  have hNexc₂ : (rNonExcedancePlaces τ) r = τ.excedanceSetᶜ ∪ L₂ := by
    ext j
    simp only [rNonExcedancePlaces_def, L₂, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff,
      mem_excedanceSet_iff, mem_rExcedancePlaces_iff]
    tauto
  have hdisj₁ : _root_.Disjoint ((rExcedancePlaces π) r) L₁ := disjoint_sdiff_self_right
  have hdisj₂ : _root_.Disjoint ((rExcedancePlaces τ) r) L₂ := disjoint_sdiff_self_right
  have hdisj₃ : _root_.Disjoint π.excedanceSetᶜ L₁ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_compl.mp hi1) (Finset.mem_sdiff.mp hi2).1
  have hdisj₄ : _root_.Disjoint τ.excedanceSetᶜ L₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_compl.mp hj1) (Finset.mem_sdiff.mp hj2).1
  have hsum_L : ∑ i ∈ L₁, ((i : ℕ) + 1) = ∑ j ∈ L₂, ((j : ℕ) + 1) := by
    rw [hL₂_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hsum_exc : (∑ i ∈ π.excedanceSet, ((i : ℕ) + 1)) =
      (∑ i ∈ (rExcedancePlaces π) r, ((i : ℕ) + 1)) + ∑ i ∈ L₁, ((i : ℕ) + 1) := by
    conv_lhs => rw [hExc₁]
    exact Finset.sum_union hdisj₁
  have hsum_exc₂ : (∑ j ∈ τ.excedanceSet, ((j : ℕ) + 1)) =
      (∑ j ∈ (rExcedancePlaces τ) r, ((j : ℕ) + 1)) + ∑ j ∈ L₂, ((j : ℕ) + 1) := by
    conv_lhs => rw [hExc₂]
    exact Finset.sum_union hdisj₂
  have hinv_L : (L₁.inversions π).card = (L₂.inversions τ).card := by
    rw [hL₂_eq]
    refine Finset.card_bij (fun q _ ↦ (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq
      rw [Finset.mem_inversions] at hq ⊢
      refine ⟨Finset.mem_map.mpr ⟨a, hq.1, rfl⟩, Finset.mem_map.mpr ⟨b, hq.2.1, rfl⟩,
        Fin.castSucc_lt_castSucc_iff.mpr hq.2.2.1, ?_⟩
      rw [(hτ_on_L₁ a hq.1).2, (hτ_on_L₁ b hq.2.1).2, Fin.castSucc_lt_castSucc_iff]
      exact hq.2.2.2
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_inversions] at huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp huv.1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp huv.2.1
      refine ⟨(a, b), ?_, rfl⟩
      rw [Finset.mem_inversions]
      have hτlt := huv.2.2.2
      simp only [Fin.castSuccEmb_apply] at hτlt
      rw [(hτ_on_L₁ a ha).2, (hτ_on_L₁ b hb).2, Fin.castSucc_lt_castSucc_iff] at hτlt
      exact ⟨ha, hb, Fin.castSucc_lt_castSucc_iff.mp huv.2.2.1, hτlt⟩
  have hL_Exc₁ :
      ((L₁ ×ˢ (rExcedancePlaces π) r).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab ⟨_, hba⟩
    rw [Finset.mem_product] at hab
    have ha := (hL₁_mem a).mp hab.1 |>.2
    have hb := (mem_rExcedancePlaces_iff π r b).mp hab.2 |>.2
    have hlt : (π b : ℕ) < (π a : ℕ) := hba
    omega
  have hL_Exc₂ :
      ((L₂ ×ˢ (rExcedancePlaces τ) r).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab ⟨_, hba⟩
    rw [Finset.mem_product] at hab
    have ha : (τ a : ℕ) + 1 < r := by
      have ha2 : a ∈ L₂ := hab.1
      rw [hL₂_eq, Finset.mem_map] at ha2
      obtain ⟨a₀, ha₀, rfl⟩ := ha2
      rw [Fin.castSuccEmb_apply, (hτ_on_L₁ a₀ ha₀).2, Fin.val_castSucc]
      exact (hL₁_mem a₀).mp ha₀ |>.2
    have hb := (mem_rExcedancePlaces_iff τ r b).mp hab.2 |>.2
    have hlt : (τ b : ℕ) < (τ a : ℕ) := hba
    omega
  have hExc_L :
      (((rExcedancePlaces π) r ×ˢ L₁).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card =
      (((rExcedancePlaces τ) r ×ˢ L₂).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card := by
    refine Finset.card_bij (fun q _ ↦ (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      rcases hq with ⟨⟨ha, hb⟩, hab, hπ⟩
      have ha_lt : a < x := hab.trans (hL₁_lt b hb)
      have hsa : p.succAbove a = a.castSucc :=
        Fin.succAbove_of_castSucc_lt p a (Fin.castSucc_lt_castSucc_iff.mpr ha_lt)
      have ha_exc : a ∈ π.excedanceSet :=
        (mem_excedanceSet_iff π a).mpr ((mem_rExcedancePlaces_iff π r a).mp ha).1
      have hτa_exc : a.castSucc ∈ τ.excedanceSet := by
        rw [← hsa]
        exact (mem_excedanceSet_hanInsertAt_succAbove π p a).mpr ha_exc
      have hτa_ge : r ≤ (τ a.castSucc : ℕ) + 1 := by
        have hle : (π a).castSucc ≤ τ a.castSucc := by
          rw [← hsa, hanInsertAt_apply_succAbove]
          exact castSucc_le_hanShift π p a
        have ha_r := (mem_rExcedancePlaces_iff π r a).mp ha |>.2
        have : (π a : ℕ) ≤ (τ a.castSucc : ℕ) := hle
        omega
      have hτa_r : a.castSucc ∈ (rExcedancePlaces τ) r :=
        (mem_rExcedancePlaces_iff τ r a.castSucc).mpr
          ⟨(mem_excedanceSet_iff τ a.castSucc).mp hτa_exc, hτa_ge⟩
      have hb₂ : b.castSucc ∈ L₂ := by rw [hL₂_eq]; exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
      have hτb_r : (τ b.castSucc : ℕ) + 1 < r := by
        rw [(hτ_on_L₁ b hb).2, Fin.val_castSucc]
        exact (hL₁_mem b).mp hb |>.2
      exact ⟨⟨hτa_r, hb₂⟩, Fin.castSucc_lt_castSucc_iff.mpr hab,
        Fin.lt_def.mpr (by omega)⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_product] at huv
      rcases huv with ⟨⟨hu, hv⟩, huv, hτ⟩
      rw [hL₂_eq, Finset.mem_map] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      have hup : u < p := huv.trans (Fin.castSucc_lt_castSucc_iff.mpr (hL₁_lt b hb))
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (Fin.lt_def.mpr hup))
      have ha_lt : a < x := Fin.castSucc_lt_castSucc_iff.mp hup
      have hsa : p.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt p a hup
      have ha_exc : a ∈ π.excedanceSet :=
        (mem_excedanceSet_hanInsertAt_succAbove π p a).mp
          (by
            rw [hsa, mem_excedanceSet_iff]
            exact (mem_rExcedancePlaces_iff τ r a.castSucc).mp hu |>.1)
      have ha_r : r ≤ (π a : ℕ) + 1 := by
        by_contra hnot
        have hpi_lt : (π a).castSucc < p := Fin.lt_def.mpr (by simp [p]; omega)
        have hτa : τ a.castSucc = (π a).castSucc := by
          rw [← hsa, hanInsertAt_apply_succAbove, hanShift_of_not (fun h ↦ hpi_lt.not_ge h.2)]
        have hτa_ge := (mem_rExcedancePlaces_iff τ r a.castSucc).mp hu |>.2
        rw [hτa, Fin.val_castSucc] at hτa_ge
        omega
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      have hb_r := (hL₁_mem b).mp hb |>.2
      exact ⟨⟨(mem_rExcedancePlaces_iff π r a).mpr ⟨(mem_excedanceSet_iff π a).mp ha_exc, ha_r⟩,
          hb⟩, Fin.castSucc_lt_castSucc_iff.mp huv, Fin.lt_def.mpr (by omega)⟩
  have hNexc_L :
      ((π.excedanceSetᶜ ×ˢ L₁).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card =
      ((τ.excedanceSetᶜ ×ˢ L₂).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card := by
    refine Finset.card_bij (fun q _ ↦ (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq ⊢
      rcases hq with ⟨⟨ha, hb⟩, hab, hπ⟩
      have ha_lt : a < x := hab.trans (hL₁_lt b hb)
      have hsa : p.succAbove a = a.castSucc :=
        Fin.succAbove_of_castSucc_lt p a (Fin.castSucc_lt_castSucc_iff.mpr ha_lt)
      have hτa_nexc : a.castSucc ∉ τ.excedanceSet := by
        rw [← hsa, mem_excedanceSet_hanInsertAt_succAbove]
        exact ha
      have hτa : τ a.castSucc = (π a).castSucc := by
        rw [← hsa, hanInsertAt_apply_succAbove, hanShift_eq_castSucc_of_notMem_excedanceSet ha]
      have hb₂ : b.castSucc ∈ L₂ := by rw [hL₂_eq]; exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
      rw [hτa, (hτ_on_L₁ b hb).2, Fin.castSucc_lt_castSucc_iff]
      exact ⟨⟨hτa_nexc, hb₂⟩, Fin.castSucc_lt_castSucc_iff.mpr hab, hπ⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at huv
      rcases huv with ⟨⟨hu, hv⟩, huv, hτ⟩
      rw [hL₂_eq, Finset.mem_map] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      have hup : u < p := huv.trans (Fin.castSucc_lt_castSucc_iff.mpr (hL₁_lt b hb))
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (Fin.lt_def.mpr hup))
      have hsa : p.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt p a hup
      have ha_nexc : a ∉ π.excedanceSet := by
        rw [← mem_excedanceSet_hanInsertAt_succAbove π p a, hsa]
        exact hu
      have hτa : τ a.castSucc = (π a).castSucc := by
        rw [← hsa, hanInsertAt_apply_succAbove, hanShift_eq_castSucc_of_notMem_excedanceSet ha_nexc]
      simp only [Fin.castSuccEmb_apply] at hτ
      rw [hτa, (hτ_on_L₁ b hb).2, Fin.castSucc_lt_castSucc_iff] at hτ
      exact ⟨(a, b), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
        exact ⟨⟨ha_nexc, hb⟩, Fin.castSucc_lt_castSucc_iff.mp huv, hτ⟩, rfl⟩
  have hL_Nexc :
      ((L₁ ×ˢ π.excedanceSetᶜ).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card =
      ((L₂ ×ˢ τ.excedanceSetᶜ).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card := by
    refine Finset.card_bij (fun q _ ↦ (q.1.castSucc, p.succAbove q.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq ⊢
      rcases hq with ⟨⟨ha, hb⟩, hab, hπ⟩
      have ha₂ : a.castSucc ∈ L₂ := by rw [hL₂_eq]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
      have hτb_nexc : p.succAbove b ∉ τ.excedanceSet := by
        rw [mem_excedanceSet_hanInsertAt_succAbove]; exact hb
      have hlt_pos : a.castSucc < p.succAbove b := by
        by_cases hbx : b.castSucc < p
        · rw [Fin.succAbove_of_castSucc_lt p b hbx, Fin.castSucc_lt_castSucc_iff]; exact hab
        · have hax : a.castSucc < p := Fin.castSucc_lt_castSucc_iff.mpr (hL₁_lt a ha)
          have hpb : p ≤ b.castSucc := not_lt.mp hbx
          exact hax.trans (hpb.trans_lt
            (by rw [Fin.succAbove_of_le_castSucc p b hpb]; exact Fin.castSucc_lt_succ))
      have hτb : τ (p.succAbove b) = (π b).castSucc := by
        rw [hanInsertAt_apply_succAbove, hanShift_eq_castSucc_of_notMem_excedanceSet hb]
      rw [hτb, (hτ_on_L₁ a ha).2, Fin.castSucc_lt_castSucc_iff]
      exact ⟨⟨ha₂, hτb_nexc⟩, hlt_pos, hπ⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 (Fin.succAbove_right_injective h.2)
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at huv
      rcases huv with ⟨⟨hu, hv⟩, huv, hτ⟩
      rw [hL₂_eq, Finset.mem_map] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      have hvp : v ≠ p := by
        rintro rfl
        rw [Fin.castSuccEmb_apply, (hτ_on_L₁ a ha).2, hanInsertAt_apply_same] at hτ
        have h1 := ((hL₁_mem a).mp ha).2
        have h2 : p ≤ hanInsertionLetter π p := le_hanInsertionLetter π p
        have hlt : (π a : ℕ) < (hanInsertionLetter π p : ℕ) := by
          have hpx : (p : ℕ) = (x : ℕ) := Fin.val_castSucc x
          have hp_le : (p : ℕ) ≤ (hanInsertionLetter π p : ℕ) := h2
          omega
        exact hlt.not_gt hτ
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hvp
      have hb_nexc : b ∉ π.excedanceSet :=
        (mem_excedanceSet_hanInsertAt_succAbove π p b).not.mp hv
      have hτb : τ (p.succAbove b) = (π b).castSucc := by
        rw [hanInsertAt_apply_succAbove, hanShift_eq_castSucc_of_notMem_excedanceSet hb_nexc]
      simp only [Fin.castSuccEmb_apply] at hτ
      rw [hτb, (hτ_on_L₁ a ha).2, Fin.castSucc_lt_castSucc_iff] at hτ
      have hab : a < b := by
        by_cases hbx : b.castSucc < p
        · simp only [Fin.castSuccEmb_apply] at huv
          rw [Fin.succAbove_of_castSucc_lt p b hbx, Fin.castSucc_lt_castSucc_iff] at huv
          exact huv
        · have hax : a < x := hL₁_lt a ha
          have hxb : x ≤ b := not_lt.mp hbx
          exact hax.trans_le hxb
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      exact ⟨⟨ha, hb_nexc⟩, hab, hτ⟩
  have hinv_exc_pi : (π.excedanceSet.inversions π).card =
      (((rExcedancePlaces π) r).inversions π).card + (L₁.inversions π).card +
        (((rExcedancePlaces π) r ×ˢ L₁).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card +
        ((L₁ ×ˢ (rExcedancePlaces π) r).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card := by
    conv_lhs => rw [hExc₁, card_inversions_union π hdisj₁]
  have hinv_exc_tau : (τ.excedanceSet.inversions τ).card =
      (((rExcedancePlaces τ) r).inversions τ).card + (L₂.inversions τ).card +
        (((rExcedancePlaces τ) r ×ˢ L₂).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card +
        ((L₂ ×ˢ (rExcedancePlaces τ) r).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card := by
    conv_lhs => rw [hExc₂, card_inversions_union τ hdisj₂]
  have hinv_nexc_pi : (((rNonExcedancePlaces π) r).inversions π).card =
      (π.excedanceSetᶜ.inversions π).card + (L₁.inversions π).card +
        ((π.excedanceSetᶜ ×ˢ L₁).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card +
        ((L₁ ×ˢ π.excedanceSetᶜ).filter fun q ↦ q.1 < q.2 ∧ π q.2 < π q.1).card := by
    conv_lhs => rw [hNexc₁, card_inversions_union π hdisj₃]
  have hinv_nexc_tau : (((rNonExcedancePlaces τ) r).inversions τ).card =
      (τ.excedanceSetᶜ.inversions τ).card + (L₂.inversions τ).card +
        ((τ.excedanceSetᶜ ×ˢ L₂).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card +
        ((L₂ ×ˢ τ.excedanceSetᶜ).filter fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1).card := by
    conv_lhs => rw [hNexc₂, card_inversions_union τ hdisj₄]
  rw [rDenert_def, denert_def, denert_def, rDenert_def]
  change (∑ j ∈ (rExcedancePlaces τ) r, ((j : ℕ) + 1)) +
      (((rExcedancePlaces τ) r).inversions τ).card +
      (((rNonExcedancePlaces τ) r).inversions τ).card +
      ((∑ i ∈ π.excedanceSet, ((i : ℕ) + 1)) + (π.excedanceSet.inversions π).card +
        (π.excedanceSetᶜ.inversions π).card) =
    (∑ j ∈ τ.excedanceSet, ((j : ℕ) + 1)) + (τ.excedanceSet.inversions τ).card +
      (τ.excedanceSetᶜ.inversions τ).card +
      ((∑ i ∈ (rExcedancePlaces π) r, ((i : ℕ) + 1)) +
        (((rExcedancePlaces π) r).inversions π).card +
        (((rNonExcedancePlaces π) r).inversions π).card)
  rw [hsum_exc, hsum_exc₂, hinv_exc_pi, hinv_exc_tau, hinv_nexc_pi, hinv_nexc_tau,
    hsum_L, hinv_L, hL_Exc₁, hL_Exc₂, hExc_L, hNexc_L, hL_Nexc]
  omega

/-- **Lemma `\ref{lemtheta}`, part (i) for `rExcedanceCount`**: when `1 ≤ r ≤ m` and either
`c = 0` or `((rDenLabelEquiv π) r).symm c = x.castSucc` with `r ≤ (x : ℕ) + 1`, applying `hanMap`
increases `rExcedanceCount` by `1` iff `(c : ℕ) > (rExcedanceCount π) r + r - 1`. -/
theorem rExcedanceCount_hanMap_of_ge {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (π : Perm (Fin m))
    (c : Fin (m + 1))
    (hc : c = 0 ∨ ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc ∧ r ≤ (x : ℕ) + 1) :
    (rExcedanceCount (hanMap π c)) r =
      if (c : ℕ) ≤ (rExcedanceCount π) r + r - 1 then
        (rExcedanceCount π) r
      else
        (rExcedanceCount π) r + 1 := by
  rcases hc with rfl | ⟨x, hx, hxr⟩
  · have hle : (0 : ℕ) ≤ (rExcedanceCount π) r + r - 1 := Nat.zero_le _
    rw [Fin.val_zero, ite_eq_left hle, hanMap_zero, rExcedanceCount_def,
      rExcedanceSet_hanInsertAt_last, Finset.card_map, rExcedanceCount_def]
  · have hsymm : ((rDenLabelEquiv π) r).symm c = (denLabelEquiv π).symm c :=
      rDenLabelEquiv_symm_eq_denLabelEquiv_symm_of_ge π hx hxr
    have hdx : (denLabelEquiv π).symm c = x.castSucc := hsymm.symm.trans hx
    have hc_val : (c : ℕ) = ((rDenLabel π) r x.castSucc : ℕ) := by
      have := ((rDenLabelEquiv π) r).apply_symm_apply c
      rw [hx, rDenLabelEquiv_apply] at this
      exact congrArg Fin.val this.symm
    have hcle_iff : (c : ℕ) ≤ (rExcedanceCount π) r + r - 1 ↔
        x.castSucc = hanInsertionLetter π x.castSucc := by
      rw [hc_val, rDenLabel_le_iff π hr1 (by omega)]
      simp only [Fin.castSucc_ne_last, false_or, Finset.mem_union, Fin.castSucc_inj]
      have hxB : x ∉ (rLowNonExcedancePlaces π) r := notMem_rLowNonExcedancePlaces_of_le π hxr
      constructor
      · rintro ⟨y, hy | hy, hyx⟩
        · subst hyx
          rw [eq_comm, hanInsertionLetter_castSucc_eq_iff, mem_rExcedanceLetters_iff]
          rw [mem_rExcedanceLetters_iff] at hy
          exact ⟨hy.1, Nat.succ_pos _⟩
        · exact absurd (hyx ▸ hy) hxB
      · intro heq
        rw [eq_comm, hanInsertionLetter_castSucc_eq_iff, mem_rExcedanceLetters_iff] at heq
        exact ⟨x, Or.inl ((mem_rExcedanceLetters_iff π r x).mpr ⟨heq.1, hxr⟩), rfl⟩
    rw [hanMap_def, hdx, rExcedanceCount_def, rExcedanceSet_hanInsertAt_castSucc_of_le π hxr]
    by_cases hcle : (c : ℕ) ≤ (rExcedanceCount π) r + r - 1
    · have heq := hcle_iff.mp hcle
      rw [ite_eq_left hcle, ite_eq_right (by rw [← heq]; exact lt_irrefl _), Finset.card_map,
        rExcedanceCount_def]
    · have hne : x.castSucc ≠ hanInsertionLetter π x.castSucc := fun h ↦ hcle (hcle_iff.mpr h)
      have hlt : x.castSucc < hanInsertionLetter π x.castSucc :=
        lt_of_le_of_ne (le_hanInsertionLetter π x.castSucc) hne
      rw [ite_eq_right hcle, ite_eq_left hlt,
        Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]),
        Finset.card_map, rExcedanceCount_def]

/-- **Lemma `\ref{lemtheta}`, part (i) for `rDenert`**: when `c = 0` or
`((rDenLabelEquiv π) r).symm c = x.castSucc` with `r ≤ (x : ℕ) + 1`, we have
`(rDenert (hanMap π c)) r = (rDenert π) r + c`. -/
theorem rDenert_hanMap_of_ge (r : ℕ) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : c = 0 ∨ ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc ∧ r ≤ (x : ℕ) + 1) :
    (rDenert (hanMap π c)) r = (rDenert π) r + (c : ℕ) := by
  rcases hc with rfl | ⟨x, hx, hxr⟩
  · rw [Fin.val_zero, add_zero, hanMap_zero, rDenert_hanInsertAt_last]
  · have hsymm : ((rDenLabelEquiv π) r).symm c = (denLabelEquiv π).symm c :=
      rDenLabelEquiv_symm_eq_denLabelEquiv_symm_of_ge π hx hxr
    have hdx : (denLabelEquiv π).symm c = x.castSucc := hsymm.symm.trans hx
    have hsum := rDenert_hanInsertAt_castSucc_add_denert_eq π hxr
    have hhan := denert_hanMap π c
    rw [hanMap_def, hdx] at hhan ⊢
    omega

/-- **Lemma `\ref{lemtheta}`, part (ii)**: when `r ≤ m` and either `c = 0` or
`((rDenLabelEquiv π) r).symm c = x.castSucc` with `r ≤ (x : ℕ) + 1`, the image `hanMap π c` has
an $r$-level grande-fixed place (so `hanMap π c ∉ rGrandeFixedCompl (m + 1) r`). -/
theorem hanMap_not_mem_rGrandeFixedCompl_of_ge {r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m))
    (c : Fin (m + 1))
    (hc : c = 0 ∨ ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc ∧ r ≤ (x : ℕ) + 1) :
    hanMap π c ∉ rGrandeFixedCompl (m + 1) r := by
  rw [mem_rGrandeFixedCompl_iff, Finset.eq_empty_iff_forall_notMem]
  push Not
  rcases hc with rfl | ⟨x, hx, hxr⟩
  · refine ⟨Fin.last m, ?_⟩
    rw [mem_rGrandeFixedSet_iff, isRGrandeFixedAt_iff, ← mem_grandeFixedSet_iff]
    exact ⟨by simp; omega, mem_grandeFixedSet_hanMap_zero π⟩
  · have hsymm : ((rDenLabelEquiv π) r).symm c = (denLabelEquiv π).symm c :=
      rDenLabelEquiv_symm_eq_denLabelEquiv_symm_of_ge π hx hxr
    refine ⟨x.castSucc, ?_⟩
    rw [mem_rGrandeFixedSet_iff, isRGrandeFixedAt_iff, ← mem_grandeFixedSet_iff]
    have hgf := mem_grandeFixedSet_hanMap π c
    rw [← hsymm, hx] at hgf
    exact ⟨by simpa using hxr, hgf⟩

end LemmaTheta

end Papers.arxiv_2408_04185

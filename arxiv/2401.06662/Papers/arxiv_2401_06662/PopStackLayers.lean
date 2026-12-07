module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v6), https://arxiv.org/abs/2401.06662v6,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.PopStack
public import PaperLib.Combinatorics.Derangements.Excedance

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Enumerating Pop-Stack Sortable Inversion Sequences by Layers and Binary Alphabet

Combinatorial enumerations for pop-stack sortable (layered) inversion sequences stratified by the
number of layers (`k = 1, 2`, `k = n`, and `k = n - 1`) and restricted to the binary alphabet
`{0, 1}`.

## Main declarations

- **Eulerian layer counts (`k = 1, 2`)**: `descentCount_eq_zero_iff_one_layer`,
  `descentCount_eq_one_iff_two_layers`, `card_popStackSortable_one_or_two_layers_eq_eulerian`,
  `card_canonical_popStackSortable_one_or_two_layers_eq_eulerian`, `perm3214Counterexample`,
  `perm3214Counterexample_not_popStackSortable`.
- **Extreme layer counts (`n` and `n - 1` layers)**: `mem_popStackSortable_n_layers_iff`,
  `card_popStackSortable_n_layers`, `mem_canonical_popStackSortable_n_layers_iff`,
  `card_canonical_popStackSortable_n_layers`, `card_popStackSortable_pred_layers_eq_tetrahedral`,
  `card_canonical_popStackSortable_pred_layers_eq_tetrahedral`.
- **Binary `{0, 1}` Cake-number enumeration**: `cakeNumber`,
  `card_popStackSortable_zero_one_eq_cakeNumber`,
  `card_canonical_popStackSortable_isZeroOne_eq_cakeNumber`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6):
- Section 3, lines 404–416 (Eulerian numbers for `k = 1, 2` layers and the `π = 3214` example):
  `descentCount_eq_zero_iff_one_layer`, `descentCount_eq_one_iff_two_layers`,
  `card_popStackSortable_one_or_two_layers_eq_eulerian`,
  `card_canonical_popStackSortable_one_or_two_layers_eq_eulerian`, `perm3214Counterexample`,
  `perm3214Counterexample_not_popStackSortable`.
- Section 3, lines 417–429 (`n` layers for all `n : ℕ`, generalizing `n ≥ 1`, and
  `binom(n + 1, 3)` for `n - 1` layers): `mem_popStackSortable_n_layers_iff`,
  `card_popStackSortable_n_layers`, `mem_canonical_popStackSortable_n_layers_iff`,
  `card_canonical_popStackSortable_n_layers`, `card_popStackSortable_pred_layers_eq_tetrahedral`,
  `card_canonical_popStackSortable_pred_layers_eq_tetrahedral`.
- Section 3, lines 431–435 (Cake numbers for `{0, 1}` pop-stack sortable inversion sequences):
  `cakeNumber`, `card_popStackSortable_zero_one_eq_cakeNumber`,
  `card_canonical_popStackSortable_isZeroOne_eq_cakeNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

private lemma getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ}
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) : l₁[k]'hk₁ = l₂[k]'hk₂ := by
  have hq := congrArg (·[k]?) h
  rwa [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, Option.some.injEq] at hq

private lemma flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x ↦ [x]).flatten = l := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private lemma mem_singleton_getLast {α : Type*} {a x : α} (hx : x ∈ ([a] : List α).getLast?) :
    x = a := by
  rw [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; exact hx.symm

private lemma mem_cons_head {α : Type*} {a x : α} {l : List α} (hx : x ∈ (a :: l).head?) :
    x = a := by
  rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact hx.symm

private lemma mem_pair_getLast {α : Type*} {a b x : α} (hx : x ∈ ([a, b] : List α).getLast?) :
    x = b := by
  rw [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
  exact hx.symm

private lemma eq_of_pairwise_lt_mem {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·)) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hm b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hm a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hm a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hm b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd (((List.pairwise_cons.mp h₂).1 a ha').trans
              ((List.pairwise_cons.mp h₁).1 b hb')) (lt_irrefl b)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x ↦
        ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact absurd ((List.pairwise_cons.mp h₁).1 x hx) (lt_irrefl x)
        · exact hx'
      · rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact absurd ((List.pairwise_cons.mp h₂).1 x hx) (lt_irrefl x)
        · exact hx'

private lemma perm_castSucc_ne_succ {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    π j.castSucc ≠ π j.succ := fun heq ↦ by
  have hv := congrArg Fin.val (π.injective heq); simp at hv

/-! ### 1. Pop-stack sortable inversion sequences with `k = 1, 2` layers and Eulerian numbers -/

private lemma eq_replicate_zero_of_isInversionSeq_pairwise_ge {e : List ℕ}
    (hinv : IsInversionSeq e) (hpw : e.Pairwise (· ≥ ·)) :
    e = List.replicate e.length 0 := by
  cases e with
  | nil => simp
  | cons a t =>
    have ha : a = 0 := hinv.head_eq_zero
    subst ha
    have ht : ∀ x ∈ t, x = 0 := fun x hx ↦
      Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hpw).1 x hx)
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    cases i with
    | zero => simp
    | succ j =>
      have hj_lt : j < t.length := by simpa using hi
      simpa using ht (t[j]'hj_lt) (List.getElem_mem hj_lt)

private lemma wordLayers_replicate_zero {n : ℕ} (hn : 1 ≤ n) :
    wordLayers (List.replicate n 0) = [List.replicate n 0] := by
  have hne : List.replicate n 0 ≠ [] := by simp; omega
  have hpw : (List.replicate n 0).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]; intros; simp
  exact (wordLayers_eq_of_decomp (L := [List.replicate n 0]) (by simp)
    (fun τ hτ ↦ by simp only [List.mem_singleton] at hτ; subst hτ; exact ⟨hne, hpw⟩)
    (List.isChain_singleton _)).symm

private lemma isPopStackSortable_one_layer_iff {n : ℕ} (hn : 1 ≤ n) {e : List ℕ}
    (he : e ∈ inversionSeqs n) :
    (IsPopStackSortableWord e ∧ (wordLayers e).length = 1) ↔ e = List.replicate n 0 := by
  obtain ⟨hlen, hinv⟩ := mem_inversionSeqs.mp he
  constructor
  · rintro ⟨_, hl1⟩
    rcases hL : wordLayers e with _ | ⟨τ, rs⟩
    · simp [hL] at hl1
    · rcases rs with _ | _
      · have hfl : τ = e := by simpa [hL] using wordLayers_flatten e
        have hpw : e.Pairwise (· ≥ ·) := hfl ▸ mem_wordLayers_pairwise_ge (hL ▸ List.mem_cons_self)
        simpa [hlen] using eq_replicate_zero_of_isInversionSeq_pairwise_ge hinv hpw
      · simp [hL] at hl1
  · rintro rfl
    rw [wordLayers_replicate_zero hn]
    exact ⟨isPopStackSortableWord_iff_isLayeredWord.mpr
      (by rw [isLayeredWord_iff, wordLayers_replicate_zero hn]; simp), rfl⟩

private lemma perm_eq_one_iff_descentCount_eq_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.descentCount = 0 ↔ π = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by simp [h1]⟩
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · rw [Equiv.Perm.descentCount_succ_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at h0
    have hsm : StrictMono π := Fin.strictMono_iff_lt_succ.mpr fun j ↦
      lt_of_le_of_ne (not_lt.mp (h0 (Finset.mem_univ j))) (perm_castSucc_ne_succ π j)
    have hge : ∀ k : ℕ, (hk : k < m + 1) → k ≤ (π ⟨k, hk⟩).1 := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.lt_of_succ_lt hk)
        have hlt : (π ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (π ⟨k + 1, hk⟩).1 :=
          hsm (Fin.lt_def.mpr (Nat.lt_succ_self k))
        omega
    have hle : ∀ d k : ℕ, (hk : k < m + 1) → m - k = d → (π ⟨k, hk⟩).1 ≤ k := by
      intro d; induction d with
      | zero => intro k hk hd; have := (π ⟨k, hk⟩).isLt; omega
      | succ d ih =>
        intro k hk hd
        have hk1 : k + 1 < m + 1 := by omega
        have hnext := ih (k + 1) hk1 (by omega)
        have hlt : (π ⟨k, hk⟩).1 < (π ⟨k + 1, hk1⟩).1 :=
          hsm (Fin.lt_def.mpr (Nat.lt_succ_self k))
        omega
    ext i
    have h1 : i.1 ≤ (π i).1 := by simpa using hge i.1 i.isLt
    have h2 : (π i).1 ≤ i.1 := by simpa using hle (m - i.1) i.1 i.isLt rfl
    simp only [Equiv.Perm.coe_one, id_eq]; omega

/-- For `1 ≤ n`, a permutation `π : Equiv.Perm (Fin n)` has `0` descents if and only if its
Lehmer-variant inversion sequence is pop-stack sortable with `1` layer. -/
theorem descentCount_eq_zero_iff_one_layer {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    π.descentCount = 0 ↔
      IsPopStackSortableWord (permToInversionSeq π) ∧
        (wordLayers (permToInversionSeq π)).length = 1 := by
  rw [isPopStackSortable_one_layer_iff hn (permToInversionSeq_mem_inversionSeqs π),
    perm_eq_one_iff_descentCount_eq_zero]
  exact ⟨fun h ↦ h ▸ permToInversionSeq_one n, fun h ↦
    permToInversionSeq_injective (h.trans (permToInversionSeq_one n).symm)⟩

private lemma strictMono_on_interval {m : ℕ} {π : Equiv.Perm (Fin (m + 1))} {a b : ℕ}
    (hstep : ∀ j : Fin m, a ≤ j.1 → j.1 < b → π j.castSucc < π j.succ) :
    ∀ {i j : Fin (m + 1)}, a ≤ i.1 → i < j → j.1 ≤ b → π i < π j := by
  intro i j hai hij hjb
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.1 = i.1 + (k + 1) :=
    ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
  induction k generalizing j with
  | zero =>
    have hj_lt : i.1 < m := by have := j.isLt; omega
    let j₀ : Fin m := ⟨i.1, hj_lt⟩
    have hi_eq : i = j₀.castSucc := Fin.ext rfl
    have hj_eq : j = j₀.succ := Fin.ext (by simp [j₀, hk])
    rw [hi_eq, hj_eq]
    exact hstep j₀ hai (by simp [j₀]; omega)
  | succ k ih =>
    let j' : Fin (m + 1) := ⟨i.1 + (k + 1), by have := j.isLt; omega⟩
    have hlt1 : π i < π j' := ih (Fin.lt_def.mpr (by simp [j'])) (by simp [j']; omega) rfl
    let j₀ : Fin m := ⟨i.1 + (k + 1), by have := j.isLt; omega⟩
    have hj'_eq : j' = j₀.castSucc := Fin.ext rfl
    have hj_eq : j = j₀.succ := Fin.ext (by simp [j₀, hk]; omega)
    rw [hj'_eq] at hlt1; rw [hj_eq]
    exact hlt1.trans (hstep j₀ (by simp [j₀]; omega) (by simp [j₀]; omega))

/-- A permutation `π : Equiv.Perm (Fin n)` has `1` descent if and only if its Lehmer-variant
inversion sequence is pop-stack sortable with `2` layers. -/
theorem descentCount_eq_one_iff_two_layers {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.descentCount = 1 ↔
      IsPopStackSortableWord (permToInversionSeq π) ∧
        (wordLayers (permToInversionSeq π)).length = 2 := by
  rcases n with _ | m
  · simp [permToInversionSeq_def]
  · constructor
    · intro hdes
      rw [Equiv.Perm.descentCount_succ_eq_card_filter, Finset.card_eq_one] at hdes
      rcases hdes with ⟨d, hd_eq⟩
      have hd_mem : d ∈ Finset.univ.filter fun j : Fin m ↦ π j.succ < π j.castSucc :=
        hd_eq ▸ Finset.mem_singleton_self d
      have hd_lt : π d.succ < π d.castSucc := (Finset.mem_filter.mp hd_mem).2
      have hother : ∀ j : Fin m, j ≠ d → π j.castSucc < π j.succ := fun j hne ↦ by
        have hnot : j ∉ Finset.univ.filter fun k : Fin m ↦ π k.succ < π k.castSucc := by
          rw [hd_eq, Finset.mem_singleton]; exact hne
        have hle : π j.castSucc ≤ π j.succ := not_lt.mp fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        exact lt_of_le_of_ne hle (perm_castSucc_ne_succ π j)
      have h_pfx_inc : ∀ {i j : Fin (m + 1)}, i < j → j.1 ≤ d.1 → π i < π j :=
        fun hij hjd ↦ strictMono_on_interval (fun k _ hkd ↦ hother k (by intro rfl; omega))
          (Nat.zero_le _) hij hjd
      have h_sfx_inc : ∀ {i j : Fin (m + 1)}, d.1 + 1 ≤ i.1 → i < j → π i < π j := by
        intro i j hid hij
        exact strictMono_on_interval (fun k hkd _ ↦ hother k (by intro rfl; omega))
          hid hij (Nat.le_of_lt_succ j.isLt)
      have he_zero : ∀ j : Fin (m + 1), j.1 ≤ d.1 → permInversionEntry π j = 0 := fun j hjd ↦ by
        rw [permInversionEntry_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨hij, hgt⟩; exact (h_pfx_inc hij hjd).not_gt hgt
      have he_pos : 0 < permInversionEntry π d.succ := by
        rw [permInversionEntry_def, Finset.card_pos]
        exact ⟨d.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_succ, hd_lt⟩⟩
      have he_anti : ∀ {j₁ j₂ : Fin (m + 1)}, d.1 + 1 ≤ j₁.1 → j₁ ≤ j₂ →
          permInversionEntry π j₂ ≤ permInversionEntry π j₁ := by
        intro j₁ j₂ hj₁ hj₁₂
        rcases eq_or_lt_of_le hj₁₂ with rfl | hlt
        · exact le_rfl
        · apply Finset.card_le_card
          intro i hi
          obtain ⟨_, hij₂, hπ⟩ := Finset.mem_filter.mp hi
          have hi_le_d : i.1 ≤ d.1 := by
            by_contra hnot
            have hid : d.1 + 1 ≤ i.1 := by omega
            exact (h_sfx_inc hid hij₂).not_gt hπ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            Fin.lt_def.mpr (by omega), (h_sfx_inc hj₁ hlt).trans hπ⟩
      let τ₁ := (permToInversionSeq π).take (d.1 + 1)
      let τ₂ := (permToInversionSeq π).drop (d.1 + 1)
      have hτ₁_eq : τ₁ = List.replicate (d.1 + 1) 0 := by
        refine List.ext_getElem (by simp [τ₁]) fun k hk₁ hk₂ ↦ ?_
        have hk_le : k ≤ d.1 := by simp [τ₁] at hk₁; omega
        simp [τ₁, List.getElem_take, he_zero ⟨k, by omega⟩ hk_le]
      have hτ₂_ne : τ₂ ≠ [] := by
        intro hnil
        have hl : τ₂.length = 0 := by simp [hnil]
        have hd_lt_m : d.1 < m := d.isLt
        simp [τ₂] at hl; omega
      have hτ₂_pw : τ₂.Pairwise (· ≥ ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [τ₂, List.getElem_drop, getElem_permToInversionSeq]
        exact he_anti (by simp) (Fin.le_def.mpr (by simp; omega))
      have hτ₂_hd : τ₂.head? = some (permInversionEntry π d.succ) := by
        rcases List.exists_cons_of_ne_nil hτ₂_ne with ⟨x, xs, hxs⟩
        have hx : x = τ₂[0]'(by simp [hxs]) := by simp [hxs]
        rw [hxs, List.head?_cons, hx]
        simp [τ₂, List.getElem_drop, Fin.succ]
      have hdecomp : wordLayers (permToInversionSeq π) = [τ₁, τ₂] := by
        refine (wordLayers_eq_of_decomp (L := [τ₁, τ₂]) ?_ ?_ ?_).symm
        · simp [τ₁, τ₂, List.take_append_drop]
        · intro σ hσ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
          rcases hσ with rfl | rfl
          · refine ⟨by simp [hτ₁_eq], ?_⟩
            rw [hτ₁_eq, List.pairwise_iff_getElem]; intros; simp
          · exact ⟨hτ₂_ne, hτ₂_pw⟩
        · rw [List.isChain_cons_cons]
          refine ⟨fun x hx y hy ↦ ?_, List.isChain_singleton _⟩
          have hx0 : x = 0 := by
            rw [hτ₁_eq, List.getLast?_replicate, ite_eq_right (Nat.succ_ne_zero _),
              Option.mem_def, Option.some.injEq] at hx
            exact hx.symm
          rw [hτ₂_hd, Option.mem_def, Option.some.injEq] at hy
          subst hx0 hy; exact he_pos
      refine ⟨isPopStackSortableWord_iff_isLayeredWord.mpr ?_, by simp [hdecomp]⟩
      rw [isLayeredWord_iff, hdecomp, List.isChain_cons_cons]
      refine ⟨fun x hx y _ ↦ ?_, List.isChain_singleton _⟩
      rw [hτ₁_eq, List.head?_replicate, ite_eq_right (Nat.succ_ne_zero _),
        Option.mem_def, Option.some.injEq] at hx
      subst hx; exact Nat.zero_le y
    · rintro ⟨hpop, hl2⟩
      have hlay := isPopStackSortableWord_iff_isLayeredWord.mp hpop
      rcases hL : wordLayers (permToInversionSeq π) with _ | ⟨τ₁, _ | ⟨τ₂, _ | _⟩⟩
      · simp [hL] at hl2
      · simp [hL] at hl2
      · have hτ₁_ne : τ₁ ≠ [] := mem_wordLayers_nonempty (hL ▸ List.mem_cons_self)
        have hτ₂_ne : τ₂ ≠ [] :=
          mem_wordLayers_nonempty (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hτ₁_pw : τ₁.Pairwise (· ≥ ·) := mem_wordLayers_pairwise_ge (hL ▸ List.mem_cons_self)
        have hτ₂_pw : τ₂.Pairwise (· ≥ ·) :=
          mem_wordLayers_pairwise_ge (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hcat : τ₁ ++ τ₂ = permToInversionSeq π := by
          simpa [hL] using wordLayers_flatten (permToInversionSeq π)
        have hτ₁_zero : τ₁ = List.replicate τ₁.length 0 :=
          eq_replicate_zero_of_isInversionSeq_pairwise_ge
            ((isInversionSeq_permToInversionSeq π).of_prefix ⟨τ₂, hcat⟩) hτ₁_pw
        have hτ₁_all0 : ∀ x ∈ τ₁, x = 0 := fun x hx ↦ by
          rw [hτ₁_zero] at hx; exact (List.mem_replicate.mp hx).2
        set p := τ₁.length with hp_def
        have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hτ₁_ne |> Nat.ne_of_gt)
        have hp_lt : p < m + 1 := by
          have hl_tot : p + τ₂.length = m + 1 := by
            simpa [← hp_def, length_permToInversionSeq] using congrArg List.length hcat
          have h2_pos : 0 < τ₂.length := List.length_pos_iff.mpr hτ₂_ne
          omega
        have he_lt_p : ∀ k : ℕ, (hk : k < p) →
            permInversionEntry π ⟨k, by omega⟩ = 0 := fun k hk ↦ by
          have hk' : k < τ₁.length := hp_def ▸ hk
          have h1 : (permToInversionSeq π)[k]'(by simp; omega) = τ₁[k]'hk' :=
            (getElem_of_eq hcat.symm (by simp; omega)
              (by rw [List.length_append]; omega)).trans (List.getElem_append_left hk')
          rw [getElem_permToInversionSeq] at h1
          rw [h1]; exact hτ₁_all0 (τ₁[k]'hk') (List.getElem_mem hk')
        have he_p_pos : 0 < permInversionEntry π ⟨p, hp_lt⟩ := by
          have hch := wordLayers_isChain_last_lt_head (permToInversionSeq π)
          rw [hL, List.isChain_cons_cons] at hch
          have hlast0 : τ₁.getLast? = some 0 := by
            rw [List.getLast?_eq_some_getLast hτ₁_ne, Option.some.injEq]
            exact hτ₁_all0 _ (List.getLast_mem hτ₁_ne)
          rcases List.exists_cons_of_ne_nil hτ₂_ne with ⟨y₀, ys, hys⟩
          have h0y : 0 < y₀ := hch.1 0 hlast0 y₀ (by simp [hys])
          have hy_eq : (permToInversionSeq π)[p]'(by simp; omega) = y₀ := by
            have h2_pos : 0 < τ₂.length := List.length_pos_iff.mpr hτ₂_ne
            rw [getElem_of_eq hcat.symm (by simp; omega) (by rw [List.length_append]; omega),
              List.getElem_append_right (hp_def.symm.le : τ₁.length ≤ p)]
            simp [← hp_def, hys]
          rw [getElem_permToInversionSeq] at hy_eq
          omega
        have he_ge_p : ∀ k : ℕ, p ≤ k → (hk : k + 1 < m + 1) →
            permInversionEntry π ⟨k + 1, hk⟩ ≤ permInversionEntry π ⟨k, by omega⟩ := by
          intro k hpk hk
          have hk₁ : k - p < τ₂.length := by
            have := congrArg List.length hcat; simp [← hp_def] at this; omega
          have hk₂ : k + 1 - p < τ₂.length := by
            have := congrArg List.length hcat; simp [← hp_def] at this; omega
          have h1 : (permToInversionSeq π)[k]'(by simp; omega) = τ₂[k - τ₁.length]'(by omega) :=
            (getElem_of_eq hcat.symm (by simp; omega) (by rw [List.length_append]; omega)).trans
              (List.getElem_append_right (by omega))
          have h2 : (permToInversionSeq π)[k + 1]'(by simp; omega) =
              τ₂[k + 1 - τ₁.length]'(by omega) :=
            (getElem_of_eq hcat.symm (by simp; omega) (by rw [List.length_append]; omega)).trans
              (List.getElem_append_right (by omega))
          rw [getElem_permToInversionSeq] at h1 h2
          rw [h1, h2]
          exact (List.pairwise_iff_getElem.mp hτ₂_pw) (k - τ₁.length) (k + 1 - τ₁.length)
            (by omega) (by omega) (by omega)
        have h_no_des_left : ∀ j : Fin m, j.1 + 1 < p → ¬ π j.succ < π j.castSucc := by
          intro j hj hlt
          have hpos : 0 < permInversionEntry π j.succ := by
            rw [permInversionEntry_def, Finset.card_pos]
            exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_succ, hlt⟩⟩
          have hz := he_lt_p (j.1 + 1) hj
          exact (hz ▸ hpos).false
        have h_no_des_right : ∀ j : Fin m, p ≤ j.1 → ¬ π j.succ < π j.castSucc := by
          intro j hj hlt
          have hsub : (Finset.univ.filter fun i : Fin (m + 1) ↦
              i < j.castSucc ∧ π j.castSucc < π i) ⊂
              (Finset.univ.filter fun i : Fin (m + 1) ↦ i < j.succ ∧ π j.succ < π i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
            · obtain ⟨_, hij, hπi⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, hij.trans Fin.castSucc_lt_succ, hlt.trans hπi⟩
            · have hmem : j.castSucc ∈ Finset.univ.filter fun i : Fin (m + 1) ↦
                  i < j.succ ∧ π j.succ < π i :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_succ, hlt⟩
              rw [← heq] at hmem
              exact (Finset.mem_filter.mp hmem).2.1.false
          have hcard_lt : permInversionEntry π j.castSucc < permInversionEntry π j.succ :=
            Finset.card_lt_card hsub
          exact not_lt_of_ge (he_ge_p j.1 hj j.succ.isLt) hcard_lt
        let d₀ : Fin m := ⟨p - 1, by omega⟩
        have hd₀_des : π d₀.succ < π d₀.castSucc := by
          rw [permInversionEntry_def, Finset.card_pos] at he_p_pos
          rcases he_p_pos with ⟨i, hi⟩
          obtain ⟨_, hip, hπi⟩ := Finset.mem_filter.mp hi
          have hid₀ : i ≤ d₀.castSucc := Fin.le_def.mpr (by simp [d₀]; have : i.1 < p := hip; omega)
          have hπ_le : π i ≤ π d₀.castSucc := by
            rcases eq_or_lt_of_le hid₀ with rfl | hlt_i
            · exact le_rfl
            · exact (strictMono_on_interval
                (fun k _ hkd ↦ lt_of_le_of_ne
                  (not_lt.mp (h_no_des_left k (by simp [d₀] at hkd; omega)))
                  (perm_castSucc_ne_succ π k))
                (Nat.zero_le _) hlt_i le_rfl).le
          have hsucc_eq : d₀.succ = ⟨p, hp_lt⟩ := Fin.ext (by simp [d₀]; omega)
          rw [hsucc_eq]; exact lt_of_lt_of_le hπi hπ_le
        rw [Equiv.Perm.descentCount_succ_eq_card_filter]
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ π j.succ < π j.castSucc) = {d₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hlt ↦ ?_, fun h ↦ h ▸ hd₀_des⟩
          rcases lt_trichotomy j.1 (p - 1) with h1 | h1 | h1
          · exact absurd hlt (h_no_des_left j (by omega))
          · exact Fin.ext h1
          · exact absurd hlt (h_no_des_right j (by omega))
        rw [hfilt, Finset.card_singleton]
      · simp [hL] at hl2

/-- For `1 ≤ n` and `k ∈ {1, 2}`, the number of pop-stack sortable inversion sequences of length
`n` with `k` layers equals the Eulerian number `n.eulerianNumber (k - 1)` (the number of
permutations in `Equiv.Perm (Fin n)` with `k - 1` descents). -/
theorem card_popStackSortable_one_or_two_layers_eq_eulerian {n k : ℕ} (hn : 1 ≤ n)
    (hk : k = 1 ∨ k = 2) :
    ((inversionSeqs n).filter fun e ↦
      IsPopStackSortableWord e ∧ (wordLayers e).length = k).card =
      n.eulerianNumber (k - 1) := by
  rw [← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]
  have hiff : ∀ π : Equiv.Perm (Fin n),
      π.descentCount = k - 1 ↔
        IsPopStackSortableWord (permToInversionSeq π) ∧
          (wordLayers (permToInversionSeq π)).length = k := fun π ↦ by
    rcases hk with rfl | rfl
    · exact descentCount_eq_zero_iff_one_layer hn π
    · exact descentCount_eq_one_iff_two_layers π
  symm
  refine Finset.card_bij (fun π _ ↦ permToInversionSeq π) ?_ ?_ ?_
  · intro π hπ
    exact Finset.mem_filter.mpr
      ⟨permToInversionSeq_mem_inversionSeqs π, (hiff π).mp (Finset.mem_filter.mp hπ).2⟩
  · intro π₁ _ π₂ _ h; exact permToInversionSeq_injective h
  · intro e he
    obtain ⟨he_mem, hprop⟩ := Finset.mem_filter.mp he
    let π := (permEquivInversionSeq n).symm ⟨e, he_mem⟩
    have hπe : permToInversionSeq π = e :=
      permToInversionSeq_symm_permEquivInversionSeq ⟨e, he_mem⟩
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, (hiff π).mpr (hπe ▸ hprop)⟩, hπe⟩

/-- Canonical `Combinatorics.InversionSequence n` form of the Eulerian layer enumeration for
`k ∈ {1, 2}` and `1 ≤ n`. -/
theorem card_canonical_popStackSortable_one_or_two_layers_eq_eulerian {n k : ℕ} (hn : 1 ≤ n)
    (hk : k = 1 ∨ k = 2) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsPopStackSortableWord (inversionSeqToList ρ) ∧
        (wordLayers (inversionSeqToList ρ)).length = k).card =
      n.eulerianNumber (k - 1) := by
  rw [← card_popStackSortable_one_or_two_layers_eq_eulerian hn hk]
  refine Finset.card_bij (fun ρ _ ↦ inversionSeqToList ρ) ?_ ?_ ?_
  · intro ρ hρ
    exact Finset.mem_filter.mpr
      ⟨inversionSeqToList_mem_inversionSeqs ρ, (Finset.mem_filter.mp hρ).2⟩
  · intro _ _ _ _ h; exact inversionSeqToList_injective h
  · intro e he
    obtain ⟨he_mem, hprop⟩ := Finset.mem_filter.mp he
    refine ⟨inversionSeqsEquiv n ⟨e, he_mem⟩, ?_, inversionSeqToList_inversionSeqsEquiv ⟨e, he_mem⟩⟩
    rw [Finset.mem_filter, inversionSeqToList_inversionSeqsEquiv]
    exact ⟨Finset.mem_univ _, hprop⟩

/-- Concrete permutation `π = 3214` (`![2, 1, 0, 3]` on `Fin 4`) having `2` descents whose
Lehmer-variant inversion sequence `[0, 1, 2, 0]` is not pop-stack sortable. -/
def perm3214Counterexample : Equiv.Perm (Fin 4) where
  toFun := ![2, 1, 0, 3]
  invFun := ![2, 1, 0, 3]
  left_inv := by decide
  right_inv := by decide

/-- Verification that `perm3214Counterexample` has `2` descents (`k - 1 = 2`) while its inversion
sequence `[0, 1, 2, 0]` fails `IsPopStackSortableWord`. -/
theorem perm3214Counterexample_not_popStackSortable :
    perm3214Counterexample.descentCount = 2 ∧
      permToInversionSeq perm3214Counterexample = [0, 1, 2, 0] ∧
      ¬ IsPopStackSortableWord (permToInversionSeq perm3214Counterexample) := by
  refine ⟨?_, by decide, by decide⟩
  rw [Equiv.Perm.descentCount_succ_eq_card_filter]; decide

/-! ### 2. Extreme layer counts: `n` layers and tetrahedral count for `n - 1` layers -/

private lemma length_flatten_ge_length {α : Type*} {L : List (List α)}
    (hne : ∀ τ ∈ L, τ ≠ []) : L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    have h1 : 1 ≤ τ.length := List.length_pos_iff.mpr (hne τ List.mem_cons_self)
    have h2 := ih fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)
    simp only [List.length_cons, List.flatten_cons, List.length_append]; omega

private lemma all_singleton_of_length_eq_flatten {α : Type*} {L : List (List α)}
    (hne : ∀ τ ∈ L, τ ≠ []) (hlen : L.length = L.flatten.length) :
    ∀ τ ∈ L, τ.length = 1 := by
  induction L with
  | nil => intro _ h; simp at h
  | cons τ L ih =>
    have h1 : 1 ≤ τ.length := List.length_pos_iff.mpr (hne τ List.mem_cons_self)
    have h2 : L.length ≤ L.flatten.length :=
      length_flatten_ge_length fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)
    simp only [List.length_cons, List.flatten_cons, List.length_append] at hlen
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ'
    · omega
    · exact ih (fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)) (by omega) σ hσ'

private lemma pairwise_lt_flatten_of_all_one {L : List (List ℕ)}
    (h1 : ∀ τ ∈ L, τ.length = 1)
    (hch : L.IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) :
    L.flatten.Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (h1 τ List.mem_cons_self)
    cases L with
    | nil => simp
    | cons τ₂ L' =>
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp
        (h1 τ₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [List.isChain_cons_cons] at hch
      have hab : a < b := hch.1 a rfl b rfl
      have ih' := ih (fun σ hσ ↦ h1 σ (List.mem_cons_of_mem _ hσ)) hch.2
      simp only [List.flatten_cons, List.singleton_append] at ih' ⊢
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih'⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp ih').1 x hx')

private lemma pairwise_lt_of_singleton_layers {e : List ℕ}
    (h1 : ∀ τ ∈ wordLayers e, τ.length = 1) : e.Pairwise (· < ·) :=
  wordLayers_flatten e ▸ pairwise_lt_flatten_of_all_one h1 (wordLayers_isChain_last_lt_head e)

private lemma pairwise_lt_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  have hle_pw := List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))
  have hnd := S.sort_nodup (· ≤ ·)
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle_pw i j hi hj hij) fun h ↦
    (by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega)

private lemma eq_range_of_isInversionSeq_pairwise_lt {e : List ℕ}
    (hinv : IsInversionSeq e) (hlt : e.Pairwise (· < ·)) : e = List.range e.length := by
  have hge : ∀ (i : ℕ) (hi : i < e.length), i ≤ e[i] := by
    intro i; induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.lt_of_succ_lt hi)
      have hstep := (List.pairwise_iff_getElem.mp hlt) i (i + 1)
        (Nat.lt_of_succ_lt hi) hi (by omega)
      omega
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hle := (isInversionSeq_iff_getElem e).mp hinv i hi
  have hge' := hge i hi
  simp only [List.getElem_range]; omega

private lemma wordLayers_range (n : ℕ) :
    wordLayers (List.range n) = (List.range n).map fun i ↦ [i] := by
  refine (wordLayers_eq_of_decomp (L := (List.range n).map fun i ↦ [i])
      (flatten_map_singleton _) ?_ ?_).symm
  · intro τ hτ
    rcases List.mem_map.mp hτ with ⟨i, _, rfl⟩
    exact ⟨by simp, List.pairwise_singleton _ i⟩
  · rw [List.isChain_map]
    exact (List.pairwise_lt_range (n := n)).isChain.imp fun _ _ h x hx y hy ↦ by
      rw [mem_singleton_getLast hx, mem_cons_head hy]; exact h

/-- An inversion sequence of length `n` is pop-stack sortable with `n` layers if and only if it is
the strictly increasing sequence `List.range n = [0, 1, ..., n - 1]`. -/
theorem mem_popStackSortable_n_layers_iff {n : ℕ} {e : List ℕ} (he : e ∈ inversionSeqs n) :
    (IsPopStackSortableWord e ∧ (wordLayers e).length = n) ↔ e = List.range n := by
  obtain ⟨hlen, hinv⟩ := mem_inversionSeqs.mp he
  constructor
  · rintro ⟨_, hln⟩
    have h1 := all_singleton_of_length_eq_flatten (L := wordLayers e)
      (fun _ h ↦ mem_wordLayers_nonempty h) (by rw [wordLayers_flatten, hlen, hln])
    simpa [hlen] using eq_range_of_isInversionSeq_pairwise_lt hinv
      (pairwise_lt_of_singleton_layers h1)
  · rintro rfl
    refine ⟨isPopStackSortableWord_iff_isLayeredWord.mpr ?_, by simp [wordLayers_range]⟩
    rw [isLayeredWord_iff, wordLayers_range, List.isChain_map]
    exact (List.pairwise_lt_range (n := n)).isChain.imp fun _ _ h x hx y hy ↦ by
      rw [mem_cons_head hx, mem_singleton_getLast hy]; exact h.le

/-- For every `n`, there is a unique pop-stack sortable inversion sequence of length `n` with
`n` layers. -/
theorem card_popStackSortable_n_layers (n : ℕ) :
    ((inversionSeqs n).filter fun e ↦
      IsPopStackSortableWord e ∧ (wordLayers e).length = n).card = 1 := by
  have heq : ((inversionSeqs n).filter fun e ↦
      IsPopStackSortableWord e ∧ (wordLayers e).length = n) = {List.range n} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨he, hp⟩ ↦ (mem_popStackSortable_n_layers_iff he).mp hp, fun h ↦ ?_⟩
    subst h
    have hmem : List.range n ∈ inversionSeqs n := by
      rw [mem_inversionSeqs, isInversionSeq_iff_getElem]
      exact ⟨by simp, fun i hi ↦ by simp⟩
    exact ⟨hmem, (mem_popStackSortable_n_layers_iff hmem).mpr rfl⟩
  rw [heq, Finset.card_singleton]

/-- Canonical `Combinatorics.InversionSequence n` characterization of `n`-layer sequences. -/
theorem mem_canonical_popStackSortable_n_layers_iff {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    (IsPopStackSortableWord (inversionSeqToList ρ) ∧
      (wordLayers (inversionSeqToList ρ)).length = n) ↔ ρ = ⊤ := by
  rw [mem_popStackSortable_n_layers_iff (inversionSeqToList_mem_inversionSeqs ρ)]
  have htop : inversionSeqToList (⊤ : Combinatorics.InversionSequence n) = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  exact ⟨fun h ↦ inversionSeqToList_injective (h.trans htop.symm), fun h ↦ h ▸ htop⟩

/-- Canonical `Combinatorics.InversionSequence n` form of the `n`-layer enumeration (for all
`n : ℕ`, generalizing `n ≥ 1`). -/
theorem card_canonical_popStackSortable_n_layers (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsPopStackSortableWord (inversionSeqToList ρ) ∧
        (wordLayers (inversionSeqToList ρ)).length = n).card = 1 :=
  Finset.card_eq_one.mpr ⟨⊤, by ext ρ; simp [mem_canonical_popStackSortable_n_layers_iff]⟩

private lemma exists_unique_len_two_of_flatten_succ {α : Type*} {L : List (List α)}
    (hne : ∀ τ ∈ L, τ ≠ []) (hlen : L.flatten.length = L.length + 1) :
    ∃ L₁ L₂ : List (List α), ∃ τ₀ : List α,
      L = L₁ ++ τ₀ :: L₂ ∧ τ₀.length = 2 ∧
        (∀ σ ∈ L₁, σ.length = 1) ∧ (∀ σ ∈ L₂, σ.length = 1) := by
  induction L with
  | nil => simp at hlen
  | cons τ L ih =>
    have h1 : 1 ≤ τ.length := List.length_pos_iff.mpr (hne τ List.mem_cons_self)
    have h2 : L.length ≤ L.flatten.length :=
      length_flatten_ge_length fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)
    simp only [List.flatten_cons, List.length_append, List.length_cons] at hlen
    rcases eq_or_lt_of_le h1 with hτ1 | hτ2
    · obtain ⟨L₁, L₂, τ₀, rfl, hlen₀, hall₁, hall₂⟩ :=
        ih (fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)) (by omega)
      refine ⟨τ :: L₁, L₂, τ₀, rfl, hlen₀, fun σ hσ ↦ ?_, hall₂⟩
      rcases List.mem_cons.mp hσ with rfl | hσ'
      · exact hτ1.symm
      · exact hall₁ σ hσ'
    · have hτ_eq : τ.length = 2 := by omega
      have hL_eq : L.length = L.flatten.length := by omega
      exact ⟨[], L, τ, rfl, hτ_eq, by simp,
        all_singleton_of_length_eq_flatten (fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)) hL_eq⟩

private lemma length_flatten_eq_length_of_all_one {α : Type*} {L : List (List α)}
    (h : ∀ σ ∈ L, σ.length = 1) : L.flatten.length = L.length := by
  induction L with
  | nil => rfl
  | cons σ R ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h σ List.mem_cons_self, ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)]
    omega

private def buildPredLayerSeq (p v : ℕ) (S : Finset ℕ) : List ℕ :=
  List.range p ++ [p, v] ++ S.sort (· ≤ ·)

private lemma predLayerSeq_layers_and_props {n p v : ℕ} {S : Finset ℕ}
    (hp : p + 2 ≤ n) (hv_le : v ≤ p) (hv_lo : p - 1 ≤ v)
    (hS_card : S.card = n - 2 - p)
    (hS_sub : ∀ x ∈ S, v < x ∧ p ≤ x ∧ x ≤ n - 1) :
    buildPredLayerSeq p v S ∈ inversionSeqs n ∧
      IsPopStackSortableWord (buildPredLayerSeq p v S) ∧
      (wordLayers (buildPredLayerSeq p v S)).length = n - 1 := by
  set t := S.sort (· ≤ ·) with ht_def
  have ht_len : t.length = n - 2 - p := by simp [ht_def, Finset.length_sort, hS_card]
  have ht_strict : t.Pairwise (· < ·) := pairwise_lt_sort S
  have ht_mem : ∀ x ∈ t, v < x ∧ p ≤ x ∧ x ≤ n - 1 := fun x hx ↦
    hS_sub x ((Finset.mem_sort (· ≤ ·)).mp (ht_def ▸ hx))
  let L : List (List ℕ) := ((List.range p).map fun i ↦ [i]) ++ [[p, v]] ++ (t.map fun x ↦ [x])
  have hflat : L.flatten = buildPredLayerSeq p v S := by
    simp [L, buildPredLayerSeq, flatten_map_singleton, ← ht_def, List.append_assoc]
  have hruns : ∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·) := by
    intro τ hτ
    simp only [L, List.mem_append, List.mem_map, List.mem_singleton] at hτ
    rcases hτ with (⟨i, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩
    · exact ⟨by simp, List.pairwise_singleton _ i⟩
    · exact ⟨by simp, List.pairwise_cons.mpr ⟨by simp [hv_le], List.pairwise_singleton _ v⟩⟩
    · exact ⟨by simp, List.pairwise_singleton _ x⟩
  have hchain : L.IsChain fun τ₁ τ₂ ↦
      (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
      (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y) := by
    have h1 : ((List.range p).map fun i ↦ [i]).IsChain fun τ₁ τ₂ ↦
        (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
        (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y) := by
      rw [List.isChain_map]
      exact (List.pairwise_lt_range (n := p)).isChain.imp fun _ _ h ↦
        ⟨fun x hx y hy ↦ by rw [mem_singleton_getLast hx, mem_cons_head hy]; exact h,
         fun x hx y hy ↦ by rw [mem_cons_head hx, mem_singleton_getLast hy]; exact h.le⟩
    have h2 : ([[p, v]] ++ (t.map fun x ↦ [x])).IsChain fun τ₁ τ₂ ↦
        (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
        (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y) := by
      cases ht_eq : t with
      | nil => simp
      | cons x₀ ts =>
        have hx₀ := ht_mem x₀ (ht_eq ▸ List.mem_cons_self)
        simp only [List.singleton_append, List.map_cons, List.isChain_cons_cons]
        refine ⟨⟨fun a ha b hb ↦ by rw [mem_pair_getLast ha, mem_cons_head hb]; exact hx₀.1,
                 fun a ha b hb ↦ by
                   rw [mem_cons_head ha, mem_singleton_getLast hb]; exact hx₀.2.1⟩, ?_⟩
        change List.IsChain _ ((x₀ :: ts).map fun x ↦ [x])
        rw [← ht_eq, List.isChain_map]
        exact ht_strict.isChain.imp fun _ _ h ↦
          ⟨fun a ha b hb ↦ by rw [mem_singleton_getLast ha, mem_cons_head hb]; exact h,
           fun a ha b hb ↦ by rw [mem_cons_head ha, mem_singleton_getLast hb]; exact h.le⟩
    rw [show L = ((List.range p).map fun i ↦ [i]) ++ ([[p, v]] ++ (t.map fun x ↦ [x])) by
      simp [L, List.append_assoc]]
    rw [List.isChain_append]
    refine ⟨h1, h2, fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_⟩
    cases hp0 : p with
    | zero => simp [hp0] at hτ₁
    | succ p' =>
      have hlast_r : ((List.range (p' + 1)).map fun i ↦ [i]).getLast? = some [p'] := by
        rw [List.range_succ, List.map_append]; simp
      rw [hp0] at hτ₁
      rw [hlast_r, Option.mem_def, Option.some.injEq] at hτ₁
      simp only [List.singleton_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hτ₂
      subst hτ₁ hτ₂
      exact ⟨fun a ha b hb ↦ by rw [mem_singleton_getLast ha, mem_cons_head hb]; omega,
             fun a ha b hb ↦ by rw [mem_cons_head ha, mem_pair_getLast hb]; omega⟩
  have hwl : wordLayers (buildPredLayerSeq p v S) = L :=
    (wordLayers_eq_of_decomp hflat hruns (hchain.imp fun _ _ h ↦ h.1)).symm
  have hlay : IsLayeredWord (buildPredLayerSeq p v S) :=
    isLayeredWord_iff_exists_layers.mpr ⟨L, hflat, hruns, hchain⟩
  have hlen_seq : (buildPredLayerSeq p v S).length = n := by
    simp [buildPredLayerSeq, ← ht_def, ht_len]; omega
  have hdef_seq : buildPredLayerSeq p v S = List.range p ++ (p :: v :: t) := by
    simp [buildPredLayerSeq, ← ht_def, List.append_assoc]
  have hinv_seq : IsInversionSeq (buildPredLayerSeq p v S) := by
    rw [isInversionSeq_iff_getElem]
    intro i hi
    have hi_n : i < n := hlen_seq ▸ hi
    by_cases hip : i < p
    · have hget : (buildPredLayerSeq p v S)[i]'hi = i := by
        rw [getElem_of_eq hdef_seq hi (by simp [ht_len]; omega),
          List.getElem_append_left (by simpa using hip), List.getElem_range]
      omega
    · by_cases hip0 : i = p
      · have hget : (buildPredLayerSeq p v S)[i]'hi = p := by
          rw [getElem_of_eq hdef_seq hi (by simp [ht_len]; omega),
            List.getElem_append_right (by simp; omega)]
          simp [hip0]
        omega
      · by_cases hip1 : i = p + 1
        · have hget : (buildPredLayerSeq p v S)[i]'hi = v := by
            rw [getElem_of_eq hdef_seq hi (by simp [ht_len]; omega),
              List.getElem_append_right (by simp; omega)]
            simp [hip1]
          omega
        · have hk_lt : i - (p + 2) < t.length := by rw [ht_len]; omega
          have hdef2 : buildPredLayerSeq p v S = (List.range p ++ [p, v]) ++ t := by
            simp [buildPredLayerSeq, ← ht_def]
          have hget : (buildPredLayerSeq p v S)[i]'hi = t[i - (p + 2)]'hk_lt := by
            rw [getElem_of_eq hdef2 hi (by simp [ht_len]; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          rw [hget]
          have hbound : ∀ r : ℕ, (hr : r < t.length) → t[r] + (t.length - 1 - r) ≤ n - 1 := by
            intro r
            induction hd : t.length - 1 - r generalizing r with
            | zero =>
              intro hr
              have := (ht_mem t[r] (List.getElem_mem hr)).2.2; omega
            | succ d ih =>
              intro hr
              have hr1 : r + 1 < t.length := by omega
              have hlt_step := (List.pairwise_iff_getElem.mp ht_strict) r (r + 1)
                hr hr1 (by omega)
              have ih' := ih (r + 1) (by omega) hr1
              omega
          have hb := hbound (i - (p + 2)) hk_lt
          omega
  refine ⟨mem_inversionSeqs.mpr ⟨hlen_seq, hinv_seq⟩,
    isPopStackSortableWord_iff_isLayeredWord.mpr hlay, ?_⟩
  rw [hwl]; simp [L, ht_len]; omega

private lemma buildPredLayerSeq_inj {p₁ v₁ p₂ v₂ : ℕ} {S₁ S₂ : Finset ℕ}
    (hv₁ : v₁ ≤ p₁) (hv₂ : v₂ ≤ p₂)
    (hS₁ : ∀ x ∈ S₁, v₁ < x) (hS₂ : ∀ x ∈ S₂, v₂ < x)
    (heq : buildPredLayerSeq p₁ v₁ S₁ = buildPredLayerSeq p₂ v₂ S₂) :
    p₁ = p₂ ∧ v₁ = v₂ ∧ S₁ = S₂ := by
  have hwl := congrArg wordLayers heq
  have hlen_p : ∀ (p v : ℕ) (S : Finset ℕ), v ≤ p → (∀ x ∈ S, v < x) →
      wordLayers (buildPredLayerSeq p v S) =
        ((List.range p).map fun i ↦ [i]) ++ [[p, v]] ++
          ((S.sort (· ≤ ·)).map fun x ↦ [x]) := by
    intro p v S hv hS
    set t := S.sort (· ≤ ·) with ht_def
    have ht_strict : t.Pairwise (· < ·) := pairwise_lt_sort S
    refine (wordLayers_eq_of_decomp ?_ ?_ ?_).symm
    · simp [buildPredLayerSeq, flatten_map_singleton, ← ht_def, List.append_assoc]
    · intro τ hτ
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ
      rcases hτ with (⟨i, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩
      · exact ⟨by simp, List.pairwise_singleton _ i⟩
      · exact ⟨by simp, List.pairwise_cons.mpr ⟨by simp [hv], List.pairwise_singleton _ v⟩⟩
      · exact ⟨by simp, List.pairwise_singleton _ x⟩
    · rw [List.append_assoc, List.isChain_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_map]
        exact (List.pairwise_lt_range (n := p)).isChain.imp fun _ _ h a ha b hb ↦ by
          rw [mem_singleton_getLast ha, mem_cons_head hb]; exact h
      · cases ht_eq : t with
        | nil => simp
        | cons x₀ ts =>
          have hx₀ : v < x₀ :=
            hS x₀ ((Finset.mem_sort (· ≤ ·)).mp (ht_def ▸ ht_eq ▸ List.mem_cons_self))
          simp only [List.singleton_append, List.map_cons, List.isChain_cons_cons]
          refine ⟨fun a ha b hb ↦ by rw [mem_pair_getLast ha, mem_cons_head hb]; exact hx₀, ?_⟩
          change List.IsChain _ ((x₀ :: ts).map fun x ↦ [x])
          rw [← ht_eq, List.isChain_map]
          exact ht_strict.isChain.imp fun _ _ h a ha b hb ↦ by
            rw [mem_singleton_getLast ha, mem_cons_head hb]; exact h
      · intro τ₁ hτ₁ τ₂ hτ₂
        cases hp0 : p with
        | zero => simp [hp0] at hτ₁
        | succ p' =>
          have hlast_r : ((List.range (p' + 1)).map fun i ↦ [i]).getLast? = some [p'] := by
            rw [List.range_succ, List.map_append]; simp
          rw [hp0, hlast_r, Option.mem_def, Option.some.injEq] at hτ₁
          simp only [List.singleton_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hτ₂
          subst hτ₁ hτ₂; intro a ha b hb; rw [mem_singleton_getLast ha, mem_cons_head hb]; omega
  rw [hlen_p p₁ v₁ S₁ hv₁ hS₁, hlen_p p₂ v₂ S₂ hv₂ hS₂] at hwl
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun L : List (List ℕ) ↦ L[p₁]?.map List.length) hwl
      have hl1 : (((List.range p₁).map fun i ↦ [i]) ++ [[p₁, v₁]] ++
          ((S₁.sort (· ≤ ·)).map fun x ↦ [x]))[p₁]? = some [p₁, v₁] := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hl2 : (((List.range p₂).map fun i ↦ [i]) ++ [[p₂, v₂]] ++
          ((S₂.sort (· ≤ ·)).map fun x ↦ [x]))[p₁]? = some [p₁] := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]; simp [hlt]
      rw [hl1, hl2] at hget; simp at hget
    · have hget := congrArg (fun L : List (List ℕ) ↦ L[p₂]?.map List.length) hwl
      have hl1 : (((List.range p₁).map fun i ↦ [i]) ++ [[p₁, v₁]] ++
          ((S₁.sort (· ≤ ·)).map fun x ↦ [x]))[p₂]? = some [p₂] := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hgt])]; simp [hgt]
      have hl2 : (((List.range p₂).map fun i ↦ [i]) ++ [[p₂, v₂]] ++
          ((S₂.sort (· ≤ ·)).map fun x ↦ [x]))[p₂]? = some [p₂, v₂] := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      rw [hl1, hl2] at hget; simp at hget
  subst hp_eq
  dsimp only [buildPredLayerSeq] at heq
  rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
  injection heq with _ heq'
  injection heq' with hv_eq hsort_eq
  change S₁.sort (· ≤ ·) = S₂.sort (· ≤ ·) at hsort_eq
  refine ⟨rfl, hv_eq, ?_⟩
  ext x; rw [← Finset.mem_sort (· ≤ ·), hsort_eq, Finset.mem_sort (· ≤ ·)]

private lemma sum_range_choose_two (m : ℕ) :
    ∑ k ∈ Finset.range m, k.choose 2 = m.choose 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 2, add_comm]

private lemma sum_range_id_eq_choose_two (m : ℕ) :
    ∑ k ∈ Finset.range m, k = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]

/-- For every `n ≥ 1`, the number of pop-stack sortable inversion sequences of length `n` with
`n - 1` layers is the tetrahedral number `(n + 1).choose 3`. -/
theorem card_popStackSortable_pred_layers_eq_tetrahedral {n : ℕ} (hn : 1 ≤ n) :
    ((inversionSeqs n).filter fun e ↦
      IsPopStackSortableWord e ∧ (wordLayers e).length = n - 1).card =
      (n + 1).choose 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hemp : ((inversionSeqs 1).filter fun e ↦
        IsPopStackSortableWord e ∧ (wordLayers e).length = 0) = ∅ := by decide
    rw [Nat.sub_self, hemp]; rfl
  · let fam1 : Finset (List ℕ) :=
      (Finset.range (n - 1)).biUnion fun p ↦
        ((Finset.Icc (p + 1) (n - 1)).powersetCard (n - 2 - p)).image
          (buildPredLayerSeq p p)
    let fam2 : Finset (List ℕ) :=
      (Finset.Ico 1 (n - 1)).biUnion fun p ↦
        ((Finset.Icc p (n - 1)).powersetCard (n - 2 - p)).image
          (buildPredLayerSeq p (p - 1))
    have hdisj : Disjoint fam1 fam2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [fam1, fam2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
        Finset.mem_Ico, Finset.mem_powersetCard] at he1 he2
      rcases he1 with ⟨p₁, hp₁, S₁, ⟨hS₁_sub, _⟩, rfl⟩
      rcases he2 with ⟨p₂, hp₂, S₂, ⟨hS₂_sub, _⟩, heq⟩
      have hinj := buildPredLayerSeq_inj le_rfl (Nat.sub_le p₂ 1)
        (fun x hx ↦ by have := Finset.mem_Icc.mp (hS₁_sub hx); omega)
        (fun x hx ↦ by have := Finset.mem_Icc.mp (hS₂_sub hx); omega) heq.symm
      rcases hinj with ⟨rfl, hv_eq, _⟩; omega
    have htarget_eq : ((inversionSeqs n).filter fun e ↦
        IsPopStackSortableWord e ∧ (wordLayers e).length = n - 1) = fam1 ∪ fam2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨he_inv, hpop, hlen_wl⟩
        obtain ⟨hlen_e, hinv⟩ := mem_inversionSeqs.mp he_inv
        have hlay := isPopStackSortableWord_iff_isLayeredWord.mp hpop
        obtain ⟨L₁, L₂, τ₀, hwl_eq, hτ₀_len, hL₁_1, hL₂_1⟩ :=
          exists_unique_len_two_of_flatten_succ (L := wordLayers e)
            (fun _ h ↦ mem_wordLayers_nonempty h)
            (by rw [wordLayers_flatten, hlen_e, hlen_wl]; omega)
        obtain ⟨a, v, rfl⟩ : ∃ a v, τ₀ = [a, v] := by
          rcases τ₀ with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> simp at hτ₀_len; exact ⟨a, v, rfl⟩
        have hcat_e : L₁.flatten ++ [a, v] ++ L₂.flatten = e := by
          simpa [hwl_eq, List.append_assoc] using wordLayers_flatten e
        set p := L₁.length with hp_def
        have hp_len : L₁.flatten.length = p := length_flatten_eq_length_of_all_one hL₁_1
        have hp_bound : p + 2 ≤ n := by
          have := congrArg List.length hcat_e; simp [hp_len] at this; omega
        have hch_lt := wordLayers_isChain_last_lt_head e
        have hch_le := isLayeredWord_iff.mp hlay
        rw [hwl_eq] at hch_lt hch_le
        have hL₁_range : L₁.flatten = List.range p := by
          have hinv₁ : IsInversionSeq L₁.flatten :=
            hinv.of_prefix ⟨[a, v] ++ L₂.flatten, by simpa [List.append_assoc] using hcat_e⟩
          simpa [hp_len] using eq_range_of_isInversionSeq_pairwise_lt hinv₁
            (pairwise_lt_flatten_of_all_one hL₁_1 (List.isChain_append.mp hch_lt).1)
        have hlast₁_of_succ : ∀ p' : ℕ, p = p' + 1 → L₁.getLast? = some [p'] := fun p' hp0 ↦ by
          have hne₁ : L₁ ≠ [] := by intro h; simp [hp_def, h] at hp0
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
            (hL₁_1 (L₁.getLast hne₁) (List.getLast_mem hne₁))
          have hfl_last : L₁.flatten.getLast? = some x := by
            conv_lhs => rw [← List.dropLast_append_getLast hne₁]
            simp [hx]
          rw [hL₁_range, hp0, List.range_succ, List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_singleton, Option.some.injEq] at hfl_last
          subst hfl_last
          rw [List.getLast?_eq_some_getLast hne₁, hx]
        have ha_eq : a = p := by
          have ha_le : a ≤ p := by
            have hcat_e' : L₁.flatten ++ (a :: v :: L₂.flatten) = e := by
              simpa [List.append_assoc] using hcat_e
            have hget : e[p]'(by omega) = a := by
              rw [getElem_of_eq hcat_e'.symm (by omega) (by simp [hp_len]),
                List.getElem_append_right (by rw [hp_len])]
              simp [hp_len]
            exact hget ▸ (isInversionSeq_iff_getElem e).mp hinv p (by omega)
          cases hp0 : p with
          | zero => omega
          | succ p' =>
            have hlt_pa : p' < a := (List.isChain_append.mp hch_lt).2.2
              [p'] (hlast₁_of_succ p' hp0) [a, v] rfl p' rfl a rfl
            omega
        subst ha_eq
        have hv_le : v ≤ p := by
          have hpw₀ := mem_wordLayers_pairwise_ge
            (hwl_eq ▸ List.mem_append_right L₁ List.mem_cons_self)
          exact (List.pairwise_cons.mp hpw₀).1 v List.mem_cons_self
        have hv_lo : p - 1 ≤ v := by
          cases hp0 : p with
          | zero => simp
          | succ p' =>
            have hle_pv := (List.isChain_append.mp hch_le).2.2 [p'] (hlast₁_of_succ p' hp0)
              [p' + 1, v] (by simp [hp0]) p' rfl v rfl
            omega
        set R := L₂.flatten with hR_def
        have hR_len : R.length = n - 2 - p := by
          have := congrArg List.length hcat_e
          simp only [List.length_append, hp_len, List.length_cons, List.length_nil] at this
          omega
        have hR_pw : R.Pairwise (· < ·) :=
          hR_def ▸ pairwise_lt_flatten_of_all_one hL₂_1 ((List.isChain_append.mp hch_lt).2.1).tail
        have hR_bounds : ∀ x ∈ R, v < x ∧ p ≤ x ∧ x ≤ n - 1 := by
          intro x hx
          have hx_le : x ≤ n - 1 := by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
            have hget : e[p + 2 + idx]'(by omega) = R[idx] := by
              rw [getElem_of_eq hcat_e.symm (by omega) (by simp [hp_len]; omega),
                List.getElem_append_right (by simp [hp_len])]
              simp [hp_len]
            have hi := (isInversionSeq_iff_getElem e).mp hinv (p + 2 + idx) (by omega)
            omega
          cases hL₂_eq : L₂ with
          | nil => simp [R, hL₂_eq] at hx
          | cons σ₀ T =>
            obtain ⟨x₀, hσ₀⟩ := List.length_eq_one_iff.mp
              (hL₂_1 σ₀ (hL₂_eq ▸ List.mem_cons_self))
            have hlt_vx₀ : v < x₀ := by
              have hc := (List.isChain_append.mp hch_lt).2.1
              rw [hL₂_eq, hσ₀, List.isChain_cons_cons] at hc
              exact hc.1 v rfl x₀ rfl
            have hle_px₀ : p ≤ x₀ := by
              have hc := (List.isChain_append.mp hch_le).2.1
              rw [hL₂_eq, hσ₀, List.isChain_cons_cons] at hc
              exact hc.1 p rfl x₀ rfl
            have hR_cons : R = x₀ :: T.flatten := by simp [R, hL₂_eq, hσ₀]
            rw [hR_cons] at hx hR_pw
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hlt_vx₀, hle_px₀, hx_le⟩
            · have hx₀_lt : x₀ < x := (List.pairwise_cons.mp hR_pw).1 x hx'
              exact ⟨hlt_vx₀.trans hx₀_lt, le_trans hle_px₀ hx₀_lt.le, hx_le⟩
        let S := R.toFinset
        have hS_sort : S.sort (· ≤ ·) = R :=
          eq_of_pairwise_lt_mem (pairwise_lt_sort S) hR_pw fun x ↦ by
            rw [Finset.mem_sort, List.mem_toFinset]
        have hS_card : S.card = n - 2 - p := by
          rw [List.card_toFinset, List.dedup_eq_self.mpr hR_pw.nodup, hR_len]
        have he_build : e = buildPredLayerSeq p v S := by
          rw [← hcat_e, hL₁_range, buildPredLayerSeq, hS_sort]
        rcases Nat.eq_or_lt_of_le hv_le with rfl | hv_lt
        · left
          simp only [fam1, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
            Finset.mem_powersetCard]
          refine ⟨p, by omega, S, ⟨fun x hx ↦ ?_, hS_card⟩, he_build.symm⟩
          obtain ⟨h1, _, h3⟩ := hR_bounds x (List.mem_toFinset.mp hx)
          exact Finset.mem_Icc.mpr ⟨by omega, h3⟩
        · right
          have hv_eq : v = p - 1 := by omega
          have hp_pos : 1 ≤ p := by omega
          subst hv_eq
          simp only [fam2, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
            Finset.mem_powersetCard]
          refine ⟨p, ⟨hp_pos, by omega⟩, S, ⟨fun x hx ↦ ?_, hS_card⟩, he_build.symm⟩
          obtain ⟨_, h2, h3⟩ := hR_bounds x (List.mem_toFinset.mp hx)
          exact Finset.mem_Icc.mpr ⟨h2, h3⟩
      · rintro (he1 | he2)
        · simp only [fam1, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
            Finset.mem_powersetCard] at he1
          rcases he1 with ⟨p, hp, S, ⟨hS_sub, hS_card⟩, rfl⟩
          exact predLayerSeq_layers_and_props (by omega) le_rfl (Nat.sub_le p 1) hS_card
            fun x hx ↦ by
              have := Finset.mem_Icc.mp (hS_sub hx); exact ⟨by omega, by omega, this.2⟩
        · simp only [fam2, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
            Finset.mem_powersetCard] at he2
          rcases he2 with ⟨p, ⟨hp1, hp2⟩, S, ⟨hS_sub, hS_card⟩, rfl⟩
          exact predLayerSeq_layers_and_props (by omega) (Nat.sub_le p 1) le_rfl hS_card
            fun x hx ↦ by
              have := Finset.mem_Icc.mp (hS_sub hx); exact ⟨by omega, this.1, this.2⟩
    have hcard1 : fam1.card = n.choose 2 := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ p ∈ Finset.range (n - 1),
            (((Finset.Icc (p + 1) (n - 1)).powersetCard (n - 2 - p)).image
              (buildPredLayerSeq p p)).card = n - 1 - p := by
          intro p hp
          rw [Finset.mem_range] at hp
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_powersetCard, Nat.card_Icc,
              show n - 1 + 1 - (p + 1) = n - 1 - p by omega]
            have hsub : n - 1 - p = (n - 2 - p) + 1 := by omega
            rw [hsub, Nat.choose_succ_self_right]
          · intro S₁ hS₁ S₂ hS₂ heq
            exact (buildPredLayerSeq_inj le_rfl le_rfl
              (fun x hx ↦ by
                have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₁).1 hx); omega)
              (fun x hx ↦ by
                have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₂).1 hx); omega) heq).2.2
        rw [Finset.sum_congr rfl hterm]
        have hrev : ∑ p ∈ Finset.range (n - 1), (n - 1 - p) = ∑ k ∈ Finset.range n, k := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ', Nat.add_zero]
          refine Finset.sum_nbij' (fun p ↦ n - 2 - p) (fun q ↦ n - 2 - q)
            (fun p hp ↦ by rw [Finset.mem_range] at hp ⊢; omega)
            (fun q hq ↦ by rw [Finset.mem_range] at hq ⊢; omega)
            (fun p hp ↦ by rw [Finset.mem_range] at hp; omega)
            (fun q hq ↦ by rw [Finset.mem_range] at hq; omega)
            (fun p hp ↦ by rw [Finset.mem_range] at hp; omega)
        rw [hrev, sum_range_id_eq_choose_two]
      · intro p₁ hp₁ p₂ hp₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_image, Finset.mem_powersetCard] at he₁ he₂
        rcases he₁ with ⟨S₁, ⟨hS₁, _⟩, rfl⟩
        rcases he₂ with ⟨S₂, ⟨hS₂, _⟩, heq⟩
        exact hne (buildPredLayerSeq_inj le_rfl le_rfl
          (fun x hx ↦ by have := Finset.mem_Icc.mp (hS₁ hx); omega)
          (fun x hx ↦ by have := Finset.mem_Icc.mp (hS₂ hx); omega) heq.symm).1
    have hcard2 : fam2.card = n.choose 3 := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ p ∈ Finset.Ico 1 (n - 1),
            (((Finset.Icc p (n - 1)).powersetCard (n - 2 - p)).image
              (buildPredLayerSeq p (p - 1))).card = (n - p).choose 2 := by
          intro p hp
          rw [Finset.mem_Ico] at hp
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_powersetCard, Nat.card_Icc,
              show n - 1 + 1 - p = n - p by omega,
              ← Nat.choose_symm (by omega : n - 2 - p ≤ n - p),
              show n - p - (n - 2 - p) = 2 by omega]
          · intro S₁ hS₁ S₂ hS₂ heq
            exact (buildPredLayerSeq_inj (Nat.sub_le p 1) (Nat.sub_le p 1)
              (fun x hx ↦ by
                have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₁).1 hx); omega)
              (fun x hx ↦ by
                have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₂).1 hx); omega) heq).2.2
        rw [Finset.sum_congr rfl hterm]
        have hbij : ∑ p ∈ Finset.Ico 1 (n - 1), (n - p).choose 2 =
            ∑ k ∈ Finset.range n, k.choose 2 := by
          have h01 : ∑ k ∈ Finset.range n, k.choose 2 = ∑ k ∈ Finset.Ico 2 n, k.choose 2 := by
            have hsp : Finset.range n = Finset.range 2 ∪ Finset.Ico 2 n := by
              ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
              simp at hk1 hk2; omega)]
            have h0 : ∑ k ∈ Finset.range 2, k.choose 2 = 0 := by decide
            rw [h0, zero_add]
          rw [h01]
          refine Finset.sum_nbij' (fun p ↦ n - p) (fun k ↦ n - k)
            (fun p hp ↦ by rw [Finset.mem_Ico] at hp ⊢; omega)
            (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
            (fun p hp ↦ by rw [Finset.mem_Ico] at hp; omega)
            (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega)
            (fun _ _ ↦ rfl)
        rw [hbij, sum_range_choose_two]
      · intro p₁ hp₁ p₂ hp₂ hne
        simp only [Finset.mem_coe, Finset.mem_Ico] at hp₁ hp₂
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_image, Finset.mem_powersetCard] at he₁ he₂
        rcases he₁ with ⟨S₁, ⟨hS₁, _⟩, rfl⟩
        rcases he₂ with ⟨S₂, ⟨hS₂, _⟩, heq⟩
        exact hne (buildPredLayerSeq_inj (Nat.sub_le p₁ 1) (Nat.sub_le p₂ 1)
          (fun x hx ↦ by have := Finset.mem_Icc.mp (hS₁ hx); omega)
          (fun x hx ↦ by have := Finset.mem_Icc.mp (hS₂ hx); omega) heq.symm).1
    rw [htarget_eq, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
    exact (Nat.choose_succ_succ n 2).symm

/-- Canonical `Combinatorics.InversionSequence n` form of the tetrahedral count for `n - 1`
layers (`1 ≤ n`). -/
theorem card_canonical_popStackSortable_pred_layers_eq_tetrahedral {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsPopStackSortableWord (inversionSeqToList ρ) ∧
        (wordLayers (inversionSeqToList ρ)).length = n - 1).card =
      (n + 1).choose 3 := by
  rw [← card_popStackSortable_pred_layers_eq_tetrahedral hn]
  refine Finset.card_bij (fun ρ _ ↦ inversionSeqToList ρ) ?_ ?_ ?_
  · intro ρ hρ
    exact Finset.mem_filter.mpr
      ⟨inversionSeqToList_mem_inversionSeqs ρ, (Finset.mem_filter.mp hρ).2⟩
  · intro _ _ _ _ h; exact inversionSeqToList_injective h
  · intro e he
    obtain ⟨he_mem, hprop⟩ := Finset.mem_filter.mp he
    refine ⟨inversionSeqsEquiv n ⟨e, he_mem⟩, ?_, inversionSeqToList_inversionSeqsEquiv ⟨e, he_mem⟩⟩
    rw [Finset.mem_filter, inversionSeqToList_inversionSeqsEquiv]
    exact ⟨Finset.mem_univ _, hprop⟩

/-! ### 3. Binary `{0, 1}` pop-stack sortable inversion sequences and Cake numbers -/

/-- The `m`-th Cake number `binom(m, 0) + binom(m, 1) + binom(m, 2) + binom(m, 3)`. -/
def cakeNumber (m : ℕ) : ℕ :=
  m.choose 0 + m.choose 1 + m.choose 2 + m.choose 3

theorem cakeNumber_def (m : ℕ) :
    cakeNumber m = m.choose 0 + m.choose 1 + m.choose 2 + m.choose 3 := rfl

private def flipPositions (e : List ℕ) : Finset ℕ :=
  (Finset.range (e.length - 1)).filter fun i ↦ e[i]? ≠ e[i + 1]?

private lemma mem_flipPositions_iff {e : List ℕ} {i : ℕ} :
    i ∈ flipPositions e ↔ ∃ hi : i + 1 < e.length, e[i]'(Nat.lt_of_succ_lt hi) ≠ e[i + 1]'hi := by
  simp only [flipPositions, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hne⟩
    have hi1 : i + 1 < e.length := by omega
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi1), List.getElem?_eq_getElem hi1] at hne
    exact ⟨hi1, fun heq ↦ hne (congrArg some heq)⟩
  · rintro ⟨hi1, hne⟩
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi1), List.getElem?_eq_getElem hi1]
    exact fun h ↦ hne (Option.some.inj h)

private def seqOfFlipPositions (n : ℕ) (T : Finset ℕ) : List ℕ :=
  List.ofFn fun j : Fin n ↦ (T.filter (· < j.1)).card % 2

@[simp] private lemma length_seqOfFlipPositions (n : ℕ) (T : Finset ℕ) :
    (seqOfFlipPositions n T).length = n := by simp [seqOfFlipPositions]

private lemma filter_lt_succ_eq {T : Finset ℕ} {i : ℕ} :
    T.filter (· < i + 1) = if i ∈ T then insert i (T.filter (· < i)) else T.filter (· < i) := by
  ext x; by_cases hi : i ∈ T <;> simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
  · refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, h'⟩
    · rcases h with rfl | ⟨hx, h'⟩
      · exact ⟨hi, by omega⟩
      · exact ⟨hx, by omega⟩
  · exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, lt_of_le_of_ne (Nat.le_of_lt_succ hlt) fun h ↦ hi (h ▸ hx)⟩,
      fun ⟨hx, hlt⟩ ↦ ⟨hx, by omega⟩⟩

private lemma seqOfFlipPositions_getElem_step {n : ℕ} (T : Finset ℕ) {i : ℕ}
    (hi : i + 1 < n) :
    ((seqOfFlipPositions n T)[i + 1]'(by simp [hi]) ≠
      (seqOfFlipPositions n T)[i]'(by simp; omega)) ↔ i ∈ T := by
  simp only [seqOfFlipPositions, List.getElem_ofFn, filter_lt_succ_eq]
  by_cases h : i ∈ T
  · simp only [h, ↓reduceIte, iff_true]
    rw [Finset.card_insert_of_notMem (by simp)]
    omega
  · simp [h]

private lemma flipPositions_seqOfFlipPositions {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.range (n - 1)) :
    flipPositions (seqOfFlipPositions n T) = T := by
  ext i
  rw [mem_flipPositions_iff]
  constructor
  · rintro ⟨hi, hne⟩
    have hi' : i + 1 < n := by simpa using hi
    exact (seqOfFlipPositions_getElem_step T hi').mp hne.symm
  · intro hiT
    have hir : i < n - 1 := Finset.mem_range.mp (hT hiT)
    have hi' : i + 1 < n := by omega
    exact ⟨by simpa using hi', ((seqOfFlipPositions_getElem_step T hi').mpr hiT).symm⟩

private lemma seqOfFlipPositions_flipPositions {e : List ℕ} (hne : e ≠ [])
    (he0 : e[0]'(List.length_pos_iff.mpr hne) = 0) (h01 : ∀ x ∈ e, x ≤ 1) :
    seqOfFlipPositions e.length (flipPositions e) = e := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [seqOfFlipPositions, List.getElem_ofFn]
  induction j with
  | zero =>
    have hemp : (flipPositions e).filter (· < 0) = ∅ := by ext x; simp
    rw [hemp, Finset.card_empty, Nat.zero_mod, he0]
  | succ j ih =>
    have hj_lt : j < e.length := Nat.lt_of_succ_lt hj₂
    have ih' := ih (by simp [hj_lt]) hj_lt
    have hej_01 : e[j] ≤ 1 := h01 e[j] (List.getElem_mem hj_lt)
    have hej1_01 : e[j + 1] ≤ 1 := h01 e[j + 1] (List.getElem_mem hj₂)
    rw [filter_lt_succ_eq]
    by_cases hmem : j ∈ flipPositions e
    · simp only [hmem, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      obtain ⟨_, hne_val⟩ := mem_flipPositions_iff.mp hmem
      omega
    · simp only [hmem, ↓reduceIte, ih']
      rw [mem_flipPositions_iff, not_exists] at hmem
      have heq_val : ¬ e[j] ≠ e[j + 1] := hmem hj₂
      push Not at heq_val; exact heq_val

private lemma avoids_120_201_of_zero_one {e : List ℕ} (h01 : ∀ x ∈ e, x ≤ 1) :
    WordAvoids e ([1, 2, 0] : List ℕ) ∧ WordAvoids e ([2, 0, 1] : List ℕ) := by
  refine ⟨wordAvoids_120_iff.mpr fun i j k hij hjk hk ⟨hki, hij_v⟩ ↦ ?_,
          wordAvoids_201_iff.mpr fun i j k hij hjk hk ⟨hjk_v, hki⟩ ↦ ?_⟩
  · have := h01 e[j] (List.getElem_mem (hjk.trans hk)); omega
  · have := h01 e[i] (List.getElem_mem (hij.trans (hjk.trans hk))); omega

private lemma exists_flipPosition_between {e : List ℕ} :
    ∀ d a : ℕ, (hb : a + d + 1 < e.length) → e[a]'(by omega) ≠ e[a + d + 1]'hb →
      ∃ t ∈ flipPositions e, a ≤ t ∧ t < a + d + 1
  | 0, a, hb, hne => ⟨a, mem_flipPositions_iff.mpr ⟨hb, hne⟩, le_rfl, by omega⟩
  | d + 1, a, hb, hne => by
    by_cases hstep : e[a]'(by omega) ≠ e[a + 1]'(by omega)
    · exact ⟨a, mem_flipPositions_iff.mpr ⟨by omega, hstep⟩, le_rfl, by omega⟩
    · push Not at hstep
      have hne' : e[a + 1]'(by omega) ≠ e[a + 1 + d + 1]'(by omega) := by
        intro heq; apply hne
        have hidx : e[a + 1 + d + 1]'(by omega) = e[a + (d + 1) + 1]'hb := by
          congr 1; omega
        omega
      obtain ⟨t, ht, hat, htb⟩ := exists_flipPosition_between d (a + 1) (by omega) hne'
      exact ⟨t, ht, by omega, by omega⟩

private lemma card_flipPositions_le_three_iff_avoids_1010 {e : List ℕ} (hne : e ≠ [])
    (he0 : e[0]'(List.length_pos_iff.mpr hne) = 0) (h01 : ∀ x ∈ e, x ≤ 1) :
    (flipPositions e).card ≤ 3 ↔ WordAvoids e ([1, 0, 1, 0] : List ℕ) := by
  constructor
  · intro hle hc
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hji, hik, hjl⟩ := wordContains_1010_iff.mp hc
    have hi_le : e[i] ≤ 1 := h01 e[i] (List.getElem_mem (hij.trans (hjk.trans (hkl.trans hl))))
    have hi1 : e[i] = 1 := by omega
    have hj0 : e[j] = 0 := by omega
    have hk1 : e[k] = 1 := by omega
    have hl0 : e[l] = 0 := by omega
    have hex_flip : ∀ a b : ℕ, (hab : a < b) → (hb : b < e.length) →
        e[a]'(hab.trans hb) ≠ e[b]'hb → ∃ t ∈ flipPositions e, a ≤ t ∧ t < b := by
      intro a b hab hb hne_ab
      obtain ⟨t, ht, hat, htb⟩ := exists_flipPosition_between (e := e) (b - a - 1) a
        (by omega) (by
          have hidx : e[a + (b - a - 1) + 1]'(by omega) = e[b]'hb := by
            congr 1; omega
          rwa [hidx])
      exact ⟨t, ht, hat, by omega⟩
    have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; rw [he0] at hi1; omega
    obtain ⟨t₀, ht₀, _, ht₀i⟩ := hex_flip 0 i hi_pos (by omega) (by omega)
    obtain ⟨t₁, ht₁, hit₁, ht₁j⟩ := hex_flip i j hij (by omega) (by omega)
    obtain ⟨t₂, ht₂, hjt₂, ht₂k⟩ := hex_flip j k hjk (by omega) (by omega)
    obtain ⟨t₃, ht₃, hkt₃, ht₃l⟩ := hex_flip k l hkl hl (by omega)
    have hsub4 : ({t₀, t₁, t₂, t₃} : Finset ℕ) ⊆ flipPositions e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({t₀, t₁, t₂, t₃} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have := Finset.card_le_card hsub4
    omega
  · intro hav
    by_contra hgt
    have h4 : 4 ≤ (flipPositions e).card := by omega
    set s := (flipPositions e).sort (· ≤ ·) with hs_def
    have hs_len : 4 ≤ s.length := by simpa [hs_def, Finset.length_sort] using h4
    have hs_strict : s.Pairwise (· < ·) := pairwise_lt_sort (flipPositions e)
    have ht_lt : ∀ r : Fin 4, s[r.1]'(by omega) + 1 < e.length := fun r ↦ by
      have hmem : s[r.1]'(by omega) ∈ flipPositions e :=
        (Finset.mem_sort (· ≤ ·)).mp (hs_def ▸ List.getElem_mem (by omega : r.1 < s.length))
      exact (mem_flipPositions_iff.mp hmem).1
    have h01_lt : s[0]'(by omega) < s[1]'(by omega) :=
      (List.pairwise_iff_getElem.mp hs_strict) 0 1 (by omega) (by omega) (by decide)
    have h12_lt : s[1]'(by omega) < s[2]'(by omega) :=
      (List.pairwise_iff_getElem.mp hs_strict) 1 2 (by omega) (by omega) (by decide)
    have h23_lt : s[2]'(by omega) < s[3]'(by omega) :=
      (List.pairwise_iff_getElem.mp hs_strict) 2 3 (by omega) (by omega) (by decide)
    have hval : ∀ r : Fin 4,
        e[s[r.1]'(by omega) + 1]'(ht_lt r) = (r.1 + 1) % 2 := by
      intro r
      have hpos := ht_lt r
      have hseq := seqOfFlipPositions_flipPositions hne he0 h01
      have hget : (seqOfFlipPositions e.length (flipPositions e))[s[r.1]'(by omega) + 1]'(by
          simp [hpos]) = e[s[r.1]'(by omega) + 1]'hpos :=
        getElem_of_eq hseq (by simp [hpos]) hpos
      simp only [seqOfFlipPositions, List.getElem_ofFn] at hget
      have hfilt_eq : (flipPositions e).filter (· < s[r.1]'(by omega) + 1) =
          (s.take (r.1 + 1)).toFinset := by
        ext x
        simp only [Finset.mem_filter, List.mem_toFinset]
        constructor
        · intro ⟨hx_mem, hx_lt⟩
          have hx_s : x ∈ s := hs_def ▸ (Finset.mem_sort (· ≤ ·)).mpr hx_mem
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx_s
          have hidx_le : idx < r.1 + 1 := by
            by_contra hge
            have hlt_sr := (List.pairwise_iff_getElem.mp hs_strict) r.1 idx
              (by omega) hidx (by omega)
            omega
          exact List.mem_take_iff_getElem.mpr ⟨idx, by simp; omega, rfl⟩
        · intro hx_take
          obtain ⟨idx, hidx, rfl⟩ := List.mem_take_iff_getElem.mp hx_take
          have hidx_s : idx < s.length := by simp at hidx; omega
          refine ⟨(Finset.mem_sort (· ≤ ·)).mp (hs_def ▸ List.getElem_mem hidx_s), ?_⟩
          rcases eq_or_lt_of_le (by simp at hidx; omega : idx ≤ r.1) with rfl | hlt_ir
          · omega
          · have := (List.pairwise_iff_getElem.mp hs_strict) idx r.1 hidx_s (by omega) hlt_ir
            omega
      have hcard_take : (s.take (r.1 + 1)).toFinset.card = r.1 + 1 := by
        rw [List.card_toFinset,
          List.dedup_eq_self.mpr (hs_strict.nodup.sublist (List.take_sublist _ _)),
          List.length_take_of_le (by omega)]
      rw [← hget, hfilt_eq, hcard_take]
    have hv0 : e[s[0]'(by omega) + 1]'(ht_lt 0) = 1 := hval 0
    have hv1 : e[s[1]'(by omega) + 1]'(ht_lt 1) = 0 := hval 1
    have hv2 : e[s[2]'(by omega) + 1]'(ht_lt 2) = 1 := hval 2
    have hv3 : e[s[3]'(by omega) + 1]'(ht_lt 3) = 0 := hval 3
    exact hav (wordContains_1010_iff.mpr
      ⟨s[0]'(by omega) + 1, s[1]'(by omega) + 1, s[2]'(by omega) + 1, s[3]'(by omega) + 1,
        by omega, by omega, by omega, ht_lt 3, by omega, by omega, by omega⟩)

/-- For every `n ≥ 1`, the number of pop-stack sortable inversion sequences of length `n`
containing only `0` and `1` equals the `(n - 1)`-st Cake number
`binom(n - 1, 0) + binom(n - 1, 1) + binom(n - 1, 2) + binom(n - 1, 3)`. -/
theorem card_popStackSortable_zero_one_eq_cakeNumber {n : ℕ} (hn : 1 ≤ n) :
    ((inversionSeqs n).filter fun e ↦
      IsPopStackSortableWord e ∧ ∀ x ∈ e, x ≤ 1).card =
      cakeNumber (n - 1) := by
  let sets := (Finset.range 4).biUnion fun k ↦ (Finset.range (n - 1)).powersetCard k
  have hcard_sets : sets.card = cakeNumber (n - 1) := by
    rw [Finset.card_biUnion]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Finset.card_powersetCard, Finset.card_range, cakeNumber_def]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro T h₁ h₂
      exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [← hcard_sets]
  refine Finset.card_bij (fun e _ ↦ flipPositions e) ?_ ?_ ?_
  · intro e he
    obtain ⟨he_inv, hpop, h01⟩ := Finset.mem_filter.mp he
    obtain ⟨hlen, hinv⟩ := mem_inversionSeqs.mp he_inv
    have hne : e ≠ [] := by intro h; simp [h] at hlen; omega
    have he0 : e[0]'(List.length_pos_iff.mpr hne) = 0 := by
      cases e with | nil => exact absurd rfl hne | cons a _ => exact hinv.head_eq_zero
    have h1010 := (isPopStackSortableWord_iff_avoids.mp hpop).2.2
    have hle3 := (card_flipPositions_le_three_iff_avoids_1010 hne he0 h01).mpr h1010
    simp only [sets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨(flipPositions e).card, by omega,
      fun i hi ↦ Finset.mem_range.mpr (by obtain ⟨hi1, _⟩ := mem_flipPositions_iff.mp hi; omega),
      rfl⟩
  · intro e₁ he₁ e₂ he₂ hfl
    obtain ⟨he₁_inv, _, h01₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂_inv, _, h01₂⟩ := Finset.mem_filter.mp he₂
    obtain ⟨hlen₁, hinv₁⟩ := mem_inversionSeqs.mp he₁_inv
    obtain ⟨hlen₂, hinv₂⟩ := mem_inversionSeqs.mp he₂_inv
    have hne₁ : e₁ ≠ [] := by intro h; simp [h] at hlen₁; omega
    have hne₂ : e₂ ≠ [] := by intro h; simp [h] at hlen₂; omega
    have he0₁ : e₁[0]'(List.length_pos_iff.mpr hne₁) = 0 := by
      cases e₁ with | nil => exact absurd rfl hne₁ | cons a _ => exact hinv₁.head_eq_zero
    have he0₂ : e₂[0]'(List.length_pos_iff.mpr hne₂) = 0 := by
      cases e₂ with | nil => exact absurd rfl hne₂ | cons a _ => exact hinv₂.head_eq_zero
    rw [← seqOfFlipPositions_flipPositions hne₁ he0₁ h01₁,
      ← seqOfFlipPositions_flipPositions hne₂ he0₂ h01₂, hlen₁, hlen₂, hfl]
  · intro T hT
    simp only [sets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard] at hT
    rcases hT with ⟨k, hk4, hT_sub, hT_card⟩
    let e := seqOfFlipPositions n T
    have hlen : e.length = n := by simp [e]
    have hne : e ≠ [] := by intro h; simp [h] at hlen; omega
    have he0 : e[0]'(List.length_pos_iff.mpr hne) = 0 := by
      simp [e, seqOfFlipPositions]
    have h01 : ∀ x ∈ e, x ≤ 1 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [e, seqOfFlipPositions, List.getElem_ofFn]; omega
    have hinv : IsInversionSeq e := by
      rw [isInversionSeq_iff_getElem]
      intro j hj
      cases j with
      | zero => rw [he0]
      | succ j' => have := h01 e[j' + 1] (List.getElem_mem hj); omega
    have hfl_eq : flipPositions e = T := flipPositions_seqOfFlipPositions hT_sub
    have h1010 : WordAvoids e ([1, 0, 1, 0] : List ℕ) :=
      (card_flipPositions_le_three_iff_avoids_1010 hne he0 h01).mp
        (by rw [hfl_eq, hT_card]; omega)
    obtain ⟨h120, h201⟩ := avoids_120_201_of_zero_one h01
    refine ⟨e, Finset.mem_filter.mpr ⟨mem_inversionSeqs.mpr ⟨hlen, hinv⟩,
      isPopStackSortableWord_iff_avoids.mpr ⟨h120, h201, h1010⟩, h01⟩, hfl_eq⟩

/-- Decidability of binary-entry membership `Combinatorics.InversionSequence.IsZeroOne`. -/
local instance instDecidablePredIsZeroOne (n : ℕ) :
    DecidablePred (Combinatorics.InversionSequence.IsZeroOne (n := n)) :=
  fun ρ ↦ decidable_of_iff (∀ i : Fin n, (ρ i : ℕ) ≤ 1)
    Combinatorics.InversionSequence.isZeroOne_iff.symm

/-- Canonical `Combinatorics.InversionSequence n` form of the Cake-number enumeration using
`Combinatorics.InversionSequence.IsZeroOne`. -/
theorem card_canonical_popStackSortable_isZeroOne_eq_cakeNumber {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsPopStackSortableWord (inversionSeqToList ρ) ∧ ρ.IsZeroOne).card =
      cakeNumber (n - 1) := by
  rw [← card_popStackSortable_zero_one_eq_cakeNumber hn]
  have h01_iff : ∀ ρ : Combinatorics.InversionSequence n,
      ρ.IsZeroOne ↔ ∀ x ∈ inversionSeqToList ρ, x ≤ 1 := fun ρ ↦ by
    rw [Combinatorics.InversionSequence.isZeroOne_iff]
    constructor
    · intro h x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [getElem_inversionSeqToList]; exact h ⟨i, by simpa using hi⟩
    · intro h i
      have hi_lt : i.1 < (inversionSeqToList ρ).length := by simp
      rw [← getElem_inversionSeqToList ρ i.1 hi_lt]
      exact h ((inversionSeqToList ρ)[i.1]'hi_lt) (List.getElem_mem hi_lt)
  refine Finset.card_bij (fun ρ _ ↦ inversionSeqToList ρ) ?_ ?_ ?_
  · intro ρ hρ
    obtain ⟨_, hp, h01⟩ := Finset.mem_filter.mp hρ
    exact Finset.mem_filter.mpr ⟨inversionSeqToList_mem_inversionSeqs ρ, hp, (h01_iff ρ).mp h01⟩
  · intro _ _ _ _ h; exact inversionSeqToList_injective h
  · intro e he
    obtain ⟨he_mem, hp, h01⟩ := Finset.mem_filter.mp he
    refine ⟨inversionSeqsEquiv n ⟨e, he_mem⟩, ?_, inversionSeqToList_inversionSeqsEquiv ⟨e, he_mem⟩⟩
    rw [Finset.mem_filter, h01_iff, inversionSeqToList_inversionSeqsEquiv]
    exact ⟨Finset.mem_univ _, hp, h01⟩

end Papers.arxiv_2401_06662

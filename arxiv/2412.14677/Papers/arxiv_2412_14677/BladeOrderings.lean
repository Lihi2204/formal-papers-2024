module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.Defs

import Mathlib.Data.Finset.Sort

/-!
# Twelve Geometric-Algebra Basis Blade Orderings and Gröbner Admissibility

This module formalizes Section II and Subsection II.A of A. Acus and A. Dargys, *"Clifford
geometric algebra: Real and complex spinor data tables"*, `arXiv:2412.14677v1`, under standard
Lean axioms.

## Main declarations

* `bladeIndexVec_injective`, `isStrictTotalOrder_baseVecGt`, `isStrictTotalOrder_bladeGt`, and
  `isStrictTotalOrder_monomialGt`: pivot characterizations and strict total order properties.
* `bladeGt_deg_lex_eq_deg_revLex_of_lt_four`, `bladeGt_invDeg_lex_eq_invDeg_revLex_of_lt_four`,
  `not_injective_bladeGt_of_lt_four`, `bladeGt_injective_of_four_le`, and `injective_bladeGt_iff`:
  sharp dimension threshold $n \ge 4$ distinguishing all twelve blade orderings.
* `sortedBlades`, `eq_sortedBlades_of_pairwise_of_length`, and `sortedBlades_four_lex` through
  `sortedBlades_four_invDeg_invRevLex`: canonical sorted blade lists and all twelve $n = 4$ lists.
* `not_isAdmissibleMonomialOrder_revLex`, `not_isAdmissibleMonomialOrder_invRevLex`,
  `not_isAdmissibleMonomialOrder_invDeg`, and `isAdmissibleMonomialOrder_monomialGt_iff`: Gröbner
  monomial-order admissibility characterization.
* `bladeIndexVec_e12_sub_e134` and `example_e12_vs_e134_comparisons`: Subsection II.A example.

## Source correspondence

* `AlgebraicSpinors.tex` Section II (lines 266–350) and Subsection II.A (`\label{ExampleOrdering}`,
  lines 352–368).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

/-! ### Decidability, pivot characterizations, and strict total order properties -/

/-- Executable Boolean decision procedure for `baseVecGt`. -/
@[expose]
def baseVecGtBool {n : ℕ} (mode : BaseBladeOrder) (u v : Fin n → ℤ) : Bool :=
  let nz := ((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)
  match mode with
  | .lex => match nz.head? with | some d => decide (0 < d) | none => false
  | .invLex => match nz.getLast? with | some d => decide (0 < d) | none => false
  | .revLex => match nz.getLast? with | some d => decide (d < 0) | none => false
  | .invRevLex => match nz.head? with | some d => decide (d < 0) | none => false

/-- Equivalence between `baseVecGtBool` and `baseVecGt`. -/
theorem baseVecGtBool_eq_true_iff {n : ℕ} (mode : BaseBladeOrder) (u v : Fin n → ℤ) :
    baseVecGtBool mode u v = true ↔ baseVecGt mode u v := by
  rw [baseVecGtBool.eq_def, baseVecGt_def]; dsimp only
  cases mode <;>
    cases (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).head? <;>
    cases (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).getLast? <;> simp

/-- Decidability of strict base vector comparison `baseVecGt`. -/
instance instDecidableBaseVecGt {n : ℕ} (mode : BaseBladeOrder) (u v : Fin n → ℤ) :
    Decidable (baseVecGt mode u v) :=
  decidable_of_iff (baseVecGtBool mode u v = true) (baseVecGtBool_eq_true_iff mode u v)

/-- Executable Boolean decision procedure for `bladeGt`. -/
@[expose]
def bladeGtBool {n : ℕ} (ord : BladeOrder) (α β : Finset (Fin n)) : Bool :=
  let ca := ((List.finRange n).filter fun i ↦ decide (i ∈ α)).length
  let cb := ((List.finRange n).filter fun i ↦ decide (i ∈ β)).length
  let bg := baseVecGtBool ord.2 (fun i ↦ if i ∈ α then ((i : ℕ) + 1 : ℤ) else 0)
    (fun i ↦ if i ∈ β then ((i : ℕ) + 1 : ℤ) else 0)
  match ord.1 with
  | .plain => bg
  | .deg => decide (cb < ca) || (decide (ca = cb) && bg)
  | .invDeg => decide (ca < cb) || (decide (ca = cb) && bg)

/-- Equivalence between `bladeGtBool` and `bladeGt`. -/
theorem bladeGtBool_eq_true_iff {n : ℕ} (ord : BladeOrder) (α β : Finset (Fin n)) :
    bladeGtBool ord α β = true ↔ bladeGt ord α β := by
  have hv : ∀ s : Finset (Fin n),
      (fun i : Fin n ↦ if i ∈ s then ((i : ℕ) + 1 : ℤ) else 0) = bladeIndexVec s :=
    fun s ↦ funext fun i ↦ (bladeIndexVec_apply s i).symm
  have hc : ∀ s : Finset (Fin n),
      ((List.finRange n).filter fun i ↦ decide (i ∈ s)).length = s.card := fun s ↦ by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]; congr 1; ext i; simp
  rw [bladeGtBool.eq_def, bladeGt_def]; dsimp only; rw [hc α, hc β, hv α, hv β]
  cases ord.1 <;> simp [baseVecGtBool_eq_true_iff]

/-- Decidability of strict basis-blade comparison `bladeGt`. -/
instance instDecidableBladeGt {n : ℕ} (ord : BladeOrder) (α β : Finset (Fin n)) :
    Decidable (bladeGt ord α β) :=
  decidable_of_iff (bladeGtBool ord α β = true) (bladeGtBool_eq_true_iff ord α β)

/-- The zero-padded 1-indexed multi-index vector `bladeIndexVec` uniquely determines the blade. -/
theorem bladeIndexVec_injective (n : ℕ) : Function.Injective (bladeIndexVec (n := n)) := by
  intro α β h; ext i; have hi := congr_fun h i
  rw [bladeIndexVec_apply, bladeIndexVec_apply] at hi
  by_cases hα : i ∈ α <;> by_cases hβ : i ∈ β <;> simp [hα, hβ] at hi ⊢ <;> omega

private lemma filter_head?_iff_of_pairwise {α : Type*} {lt : α → α → Prop}
    (hasym : ∀ x y, lt x y → ¬ lt y x) {l : List α} (hmem : ∀ x, x ∈ l) (hord : l.Pairwise lt)
    (P : α → Bool) {Q : α → Prop} (hQP : ∀ x, Q x → P x = true) :
    (match (l.filter P).head? with | some i => Q i | none => False) ↔
      ∃ i : α, (∀ j, lt j i → P j = false) ∧ Q i := by
  have hsub : (l.filter P).Pairwise lt := hord.sublist List.filter_sublist
  cases h : l.filter P with
  | nil =>
      refine ⟨False.elim, fun ⟨i, _, hQi⟩ ↦ ?_⟩
      have hi : i ∈ l.filter P := List.mem_filter.mpr ⟨hmem i, hQP i hQi⟩
      rw [h] at hi; exact List.not_mem_nil hi
  | cons a rest =>
      have haP : P a = true := (List.mem_filter.mp (by simp [h] : a ∈ l.filter P)).2
      rw [h, List.pairwise_cons] at hsub
      have ha_min : ∀ j, lt j a → P j = false := fun j hja ↦ by
        by_contra hjP; rw [Bool.not_eq_false] at hjP
        rcases List.mem_cons.mp (h ▸ List.mem_filter.mpr ⟨hmem j, hjP⟩) with rfl | hj_r
        · exact hasym j j hja hja
        · exact hasym j a hja (hsub.1 j hj_r)
      refine ⟨fun hQa ↦ ⟨a, ha_min, hQa⟩, fun ⟨i, hi_min, hQi⟩ ↦ ?_⟩
      rcases List.mem_cons.mp (h ▸ List.mem_filter.mpr ⟨hmem i, hQP i hQi⟩) with rfl | hi_r
      · exact hQi
      · exact Bool.noConfusion (haP.symm.trans (hi_min a (hsub.1 i hi_r)))

private lemma head_nz_iff {n : ℕ} (u v : Fin n → ℤ) (c : ℤ → Prop) (hc : ∀ d, c d → d ≠ 0) :
    (match (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).head? with
      | some d => c d | none => False) ↔
      ∃ i : Fin n, (∀ j < i, u j = v j) ∧ c (u i - v i) := by
  rw [List.filter_map, List.head?_map]
  have hfw := filter_head?_iff_of_pairwise (lt := (· < ·)) (fun _ _ ↦ lt_asymm)
    List.mem_finRange (List.pairwise_lt_finRange n) _ (Q := fun i ↦ c (u i - v i))
    (fun _ hi ↦ decide_eq_true (hc _ hi))
  cases ho : (List.filter ((fun x ↦ decide (x ≠ 0)) ∘ fun i ↦ u i - v i)
      (List.finRange n)).head? <;>
    (dsimp only [Function.comp_def] at ho hfw; rw [ho] at hfw
     dsimp only at hfw ⊢; exact hfw.trans (by simp [sub_eq_zero]))

private lemma last_nz_iff {n : ℕ} (u v : Fin n → ℤ) (c : ℤ → Prop) (hc : ∀ d, c d → d ≠ 0) :
    (match (((List.finRange n).map fun i ↦ u i - v i).filter (· ≠ 0)).getLast? with
      | some d => c d | none => False) ↔
      ∃ i : Fin n, (∀ j, i < j → u j = v j) ∧ c (u i - v i) := by
  rw [List.filter_map, List.getLast?_eq_head?_reverse, ← List.map_reverse, ← List.filter_reverse,
    List.head?_map]
  have hfw := filter_head?_iff_of_pairwise (lt := fun a b ↦ b < a) (fun _ _ ↦ lt_asymm)
    (fun i ↦ List.mem_reverse.mpr (List.mem_finRange i))
    (List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)) _ (Q := fun i ↦ c (u i - v i))
    (fun _ hi ↦ decide_eq_true (hc _ hi))
  cases ho : (List.filter ((fun x ↦ decide (x ≠ 0)) ∘ fun i ↦ u i - v i)
      (List.finRange n).reverse).head? <;>
    (dsimp only [Function.comp_def] at ho hfw; rw [ho] at hfw
     dsimp only at hfw ⊢; exact hfw.trans (by simp [sub_eq_zero]))

/-- Leftmost-pivot characterization of `Lex` ordering on $\mathbb{Z}^n$. -/
theorem baseVecGt_lex_iff {n : ℕ} {u v : Fin n → ℤ} :
    baseVecGt .lex u v ↔ ∃ i : Fin n, (∀ j < i, u j = v j) ∧ v i < u i := by
  rw [baseVecGt_def]; dsimp only
  convert head_nz_iff u v (fun d ↦ 0 < d) (fun _ h ↦ ne_of_gt h) using 2
  simp

/-- Leftmost-pivot characterization of `InvRevLex` ordering on $\mathbb{Z}^n$. -/
theorem baseVecGt_invRevLex_iff {n : ℕ} {u v : Fin n → ℤ} :
    baseVecGt .invRevLex u v ↔ ∃ i : Fin n, (∀ j < i, u j = v j) ∧ u i < v i := by
  rw [baseVecGt_def]; dsimp only
  convert head_nz_iff u v (fun d ↦ d < 0) (fun _ h ↦ ne_of_lt h) using 2
  simp [sub_neg]

/-- Rightmost-pivot characterization of `InvLex` ordering on $\mathbb{Z}^n$. -/
theorem baseVecGt_invLex_iff {n : ℕ} {u v : Fin n → ℤ} :
    baseVecGt .invLex u v ↔ ∃ i : Fin n, (∀ j, i < j → u j = v j) ∧ v i < u i := by
  rw [baseVecGt_def]; dsimp only
  convert last_nz_iff u v (fun d ↦ 0 < d) (fun _ h ↦ ne_of_gt h) using 2
  simp

/-- Rightmost-pivot characterization of `RevLex` ordering on $\mathbb{Z}^n$. -/
theorem baseVecGt_revLex_iff {n : ℕ} {u v : Fin n → ℤ} :
    baseVecGt .revLex u v ↔ ∃ i : Fin n, (∀ j, i < j → u j = v j) ∧ u i < v i := by
  rw [baseVecGt_def]; dsimp only
  convert last_nz_iff u v (fun d ↦ d < 0) (fun _ h ↦ ne_of_lt h) using 2
  simp [sub_neg]

private lemma baseVecGt_invRevLex_iff_lex_flip {n : ℕ} (u v : Fin n → ℤ) :
    baseVecGt .invRevLex u v ↔ baseVecGt .lex v u := by
  rw [baseVecGt_invRevLex_iff, baseVecGt_lex_iff]
  exact exists_congr fun _ ↦ and_congr_left' (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm)

private lemma baseVecGt_revLex_iff_invLex_flip {n : ℕ} (u v : Fin n → ℤ) :
    baseVecGt .revLex u v ↔ baseVecGt .invLex v u := by
  rw [baseVecGt_revLex_iff, baseVecGt_invLex_iff]
  exact exists_congr fun _ ↦ and_congr_left' (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm)

private lemma baseVecGt_invLex_iff_lex_comp_rev {n : ℕ} (u v : Fin n → ℤ) :
    baseVecGt .invLex u v ↔ baseVecGt .lex (u ∘ Fin.rev) (v ∘ Fin.rev) := by
  rw [baseVecGt_invLex_iff, baseVecGt_lex_iff]
  refine ⟨fun ⟨i, hi_eq, hi_lt⟩ ↦ ⟨i.rev, fun j hj ↦ hi_eq j.rev
      (by simp only [Fin.lt_def, Fin.val_rev] at hj ⊢; omega), by simp [hi_lt]⟩,
    fun ⟨i, hi_eq, hi_lt⟩ ↦ ⟨i.rev, fun j hj ↦ ?_, by simpa [Function.comp_apply] using hi_lt⟩⟩
  simpa [Function.comp_apply] using
    hi_eq j.rev (by simp only [Fin.lt_def, Fin.val_rev] at hj ⊢; omega)

private lemma sto_swap {α : Type*} {r : α → α → Prop} (hr : IsStrictTotalOrder α r) :
    IsStrictTotalOrder α (fun x y ↦ r y x) :=
  { irrefl := fun x h ↦ hr.irrefl x h, trans := fun x y z h₁ h₂ ↦ hr.trans z y x h₂ h₁,
    trichotomous := fun x y h₁ h₂ ↦ hr.trichotomous x y h₂ h₁ }

private lemma sto_comap {α β : Type*} {r : β → β → Prop} (hr : IsStrictTotalOrder β r)
    {f : α → β} (hf : Function.Injective f) : IsStrictTotalOrder α (fun x y ↦ r (f x) (f y)) :=
  { irrefl := fun x h ↦ hr.irrefl (f x) h, trans := fun _ _ _ h₁ h₂ ↦ hr.trans _ _ _ h₁ h₂,
    trichotomous := fun _ _ h₁ h₂ ↦ hf (hr.trichotomous _ _ h₁ h₂) }

private lemma sto_of_iff {α : Type*} {r s : α → α → Prop} (hr : IsStrictTotalOrder α r)
    (h : ∀ x y, s x y ↔ r x y) : IsStrictTotalOrder α s :=
  { irrefl := fun x hx ↦ hr.irrefl x ((h x x).mp hx),
    trans := fun x y z h₁ h₂ ↦ (h x z).mpr (hr.trans x y z ((h x y).mp h₁) ((h y z).mp h₂)),
    trichotomous := fun x y h₁ h₂ ↦
      hr.trichotomous x y (fun hxy ↦ h₁ ((h x y).mpr hxy)) (fun hyx ↦ h₂ ((h y x).mpr hyx)) }

private lemma sto_baseVecGt_lex (n : ℕ) : IsStrictTotalOrder (Fin n → ℤ) (baseVecGt .lex) where
  irrefl u h := by rcases baseVecGt_lex_iff.mp h with ⟨i, _, hi⟩; exact lt_irrefl (u i) hi
  trans u v w huv hvw := by
    rcases baseVecGt_lex_iff.mp huv with ⟨i, hi_eq, hi_lt⟩
    rcases baseVecGt_lex_iff.mp hvw with ⟨k, hk_eq, hk_lt⟩; rw [baseVecGt_lex_iff]
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact ⟨i, fun j hj ↦ (hi_eq j hj).trans (hk_eq j (hj.trans hik)), hk_eq i hik ▸ hi_lt⟩
    · exact ⟨i, fun j hj ↦ (hi_eq j hj).trans (hk_eq j hj), hk_lt.trans hi_lt⟩
    · exact ⟨k, fun j hj ↦ (hi_eq j (hj.trans hki)).trans (hk_eq j hj), hi_eq k hki ▸ hk_lt⟩
  trichotomous u v h₁ h₂ := by
    by_contra huv
    let s : Finset (Fin n) := Finset.univ.filter fun k ↦ u k ≠ v k
    have hs : s.Nonempty := let ⟨k, hk⟩ := Function.ne_iff.mp huv
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have hi_min : ∀ j < s.min' hs, u j = v j := fun j hj ↦ by_contra fun hne_j ↦
      not_le_of_gt hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.min'_mem s hs)).2 with hlt | hgt
    · exact h₂ (baseVecGt_lex_iff.mpr ⟨s.min' hs, fun j hj ↦ (hi_min j hj).symm, hlt⟩)
    · exact h₁ (baseVecGt_lex_iff.mpr ⟨s.min' hs, hi_min, hgt⟩)

/-- Every base comparison mode (`Lex`, `InvLex`, `RevLex`, `InvRevLex`) defines a strict total
order on $\mathbb{Z}^n$. -/
theorem isStrictTotalOrder_baseVecGt (n : ℕ) (mode : BaseBladeOrder) :
    IsStrictTotalOrder (Fin n → ℤ) (baseVecGt mode) := by
  have hlex := sto_baseVecGt_lex n
  have hinvLex : IsStrictTotalOrder (Fin n → ℤ) (baseVecGt .invLex) := sto_of_iff
    (sto_comap hlex fun _ _ h ↦ funext fun i ↦ by simpa using congr_fun h i.rev)
    baseVecGt_invLex_iff_lex_comp_rev
  cases mode with
  | lex => exact hlex
  | invLex => exact hinvLex
  | revLex => exact sto_of_iff (sto_swap hinvLex) baseVecGt_revLex_iff_invLex_flip
  | invRevLex => exact sto_of_iff (sto_swap hlex) baseVecGt_invRevLex_iff_lex_flip

/-- Converse strict-less-than form of `isStrictTotalOrder_baseVecGt`. -/
theorem isStrictTotalOrder_flip_baseVecGt (n : ℕ) (mode : BaseBladeOrder) :
    IsStrictTotalOrder (Fin n → ℤ) (fun u v ↦ baseVecGt mode v u) :=
  sto_swap (isStrictTotalOrder_baseVecGt n mode)

private lemma sto_lexByKey {α : Type*} (key : α → ℤ) {r : α → α → Prop}
    (hr : IsStrictTotalOrder α r) :
    IsStrictTotalOrder α (fun x y ↦ key x < key y ∨ (key x = key y ∧ r x y)) where
  irrefl x h := h.elim (lt_irrefl _) fun ⟨_, hrx⟩ ↦ hr.irrefl x hrx
  trans x y z hxy hyz := by
    rcases hxy with h₁ | ⟨e₁, r₁⟩ <;> rcases hyz with h₂ | ⟨e₂, r₂⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₁.symm ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, hr.trans x y z r₁ r₂⟩
  trichotomous x y h₁ h₂ := by
    have hk := le_antisymm (not_lt.mp fun h ↦ h₂ (Or.inl h)) (not_lt.mp fun h ↦ h₁ (Or.inl h))
    exact hr.trichotomous x y (fun h ↦ h₁ (Or.inr ⟨hk, h⟩)) (fun h ↦ h₂ (Or.inr ⟨hk.symm, h⟩))

private lemma sto_gradedVecGt (n : ℕ) (ord : BladeOrder) (degFn : (Fin n → ℤ) → ℤ) :
    IsStrictTotalOrder (Fin n → ℤ) (gradedVecGt ord degFn) := by
  have hb := isStrictTotalOrder_baseVecGt n ord.2
  rcases ord with ⟨_ | _ | _, b⟩
  · exact sto_of_iff hb fun _ _ ↦ by simp [gradedVecGt_def]
  · exact sto_of_iff (sto_lexByKey (fun u ↦ -degFn u) hb) fun _ _ ↦ by simp [gradedVecGt_def]
  · exact sto_of_iff (sto_lexByKey degFn hb) fun _ _ ↦ by simp [gradedVecGt_def]

/-- Every one of the twelve basis-blade orderings `bladeGt ord` defines a strict total order on
`Finset (Fin n)`. -/
theorem isStrictTotalOrder_bladeGt (n : ℕ) (ord : BladeOrder) :
    IsStrictTotalOrder (Finset (Fin n)) (bladeGt ord) := by
  have hb := sto_comap (isStrictTotalOrder_baseVecGt n ord.2) (bladeIndexVec_injective n)
  rcases ord with ⟨_ | _ | _, b⟩
  · exact sto_of_iff hb fun _ _ ↦ by simp [bladeGt_def]
  · exact sto_of_iff (sto_lexByKey (fun α ↦ -(α.card : ℤ)) hb) fun _ _ ↦ by simp [bladeGt_def]
  · exact sto_of_iff (sto_lexByKey (fun α ↦ (α.card : ℤ)) hb) fun _ _ ↦ by simp [bladeGt_def]

/-- Every one of the twelve induced monomial comparisons `monomialGt ord` defines a strict total
order on $\mathbb{N}^n$ (stated on the `<` relation `fun a b ↦ monomialGt ord b a`). -/
theorem isStrictTotalOrder_monomialGt (n : ℕ) (ord : BladeOrder) :
    IsStrictTotalOrder (Fin n → ℕ) (fun a b ↦ monomialGt ord b a) := by
  have hinj : Function.Injective (fun (a : Fin n → ℕ) (i : Fin n) ↦ (a i : ℤ)) :=
    fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congr_fun h i)
  exact sto_swap (sto_of_iff (sto_comap (sto_gradedVecGt n ord (fun v ↦ ∑ i, v i)) hinj)
    fun _ _ ↦ by rw [monomialGt_def])

/-! ### Exact dimension threshold $n \ge 4$ to distinguish all twelve orderings -/

private lemma lex_and_revLex_of_single_sdiff {n : ℕ} {α β : Finset (Fin n)} {x y : Fin n}
    (hx : α \ β = {x}) (hy : β \ α = {y}) (hxy : x < y) :
    baseVecGt .lex (bladeIndexVec α) (bladeIndexVec β) ∧
      baseVecGt .revLex (bladeIndexVec α) (bladeIndexVec β) := by
  have hx_m : x ∈ α ∧ x ∉ β := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)
  have hy_m : y ∈ β ∧ y ∉ α := Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)
  have heq : ∀ k : Fin n, k ≠ x → k ≠ y → bladeIndexVec α k = bladeIndexVec β k :=
    fun k hkx hky ↦ by
      have hk1 : k ∉ α \ β := by rw [hx]; simp [hkx]
      have hk2 : k ∉ β \ α := by rw [hy]; simp [hky]
      have hiff : k ∈ α ↔ k ∈ β :=
        ⟨fun h ↦ by_contra fun hb ↦ hk1 (Finset.mem_sdiff.mpr ⟨h, hb⟩),
         fun h ↦ by_contra fun ha ↦ hk2 (Finset.mem_sdiff.mpr ⟨h, ha⟩)⟩
      simp [bladeIndexVec_apply, hiff]
  exact ⟨baseVecGt_lex_iff.mpr ⟨x, fun j hj ↦ heq j (ne_of_lt hj) (ne_of_lt (hj.trans hxy)),
      by simp [bladeIndexVec_apply, hx_m.1, hx_m.2]⟩,
    baseVecGt_revLex_iff.mpr ⟨y, fun j hj ↦ heq j (ne_of_gt (hxy.trans hj)) (ne_of_gt hj),
      by simp [bladeIndexVec_apply, hy_m.1, hy_m.2]⟩⟩

private lemma baseVecGt_lex_iff_revLex_of_card_eq_of_lt_four {n : ℕ} (hn : n < 4)
    {α β : Finset (Fin n)} (hc : α.card = β.card) :
    baseVecGt .lex (bladeIndexVec α) (bladeIndexVec β) ↔
      baseVecGt .revLex (bladeIndexVec α) (bladeIndexVec β) := by
  by_cases hEq : α = β
  · subst hEq; exact iff_of_false ((isStrictTotalOrder_baseVecGt n .lex).irrefl _)
      ((isStrictTotalOrder_baseVecGt n .revLex).irrefl _)
  · have hpos : 1 ≤ (α \ β).card := (Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hEq (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h0) hc.ge)).card_pos
    have hcomm : (α \ β).card = (β \ α).card := Finset.card_sdiff_eq_card_sdiff_iff.mpr hc
    have hdisj : Disjoint (α \ β) (β \ α) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
    have hunion : (α \ β).card + (β \ α).card ≤ n := by
      have := Finset.card_le_univ ((α \ β) ∪ (β \ α))
      rwa [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
    rcases Finset.card_eq_one.mp (by omega : (α \ β).card = 1) with ⟨x, hx⟩
    rcases Finset.card_eq_one.mp (by omega : (β \ α).card = 1) with ⟨y, hy⟩
    have hxy : x ≠ y := fun h ↦ (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
      (h ▸ (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact iff_of_true (lex_and_revLex_of_single_sdiff hx hy hlt).1
        (lex_and_revLex_of_single_sdiff hx hy hlt).2
    · have h := lex_and_revLex_of_single_sdiff hy hx hgt
      exact iff_of_false
        (fun h₁ ↦ (isStrictTotalOrder_baseVecGt n .lex).irrefl _
          ((isStrictTotalOrder_baseVecGt n .lex).trans _ _ _ h₁ h.1))
        (fun h₁ ↦ (isStrictTotalOrder_baseVecGt n .revLex).irrefl _
          ((isStrictTotalOrder_baseVecGt n .revLex).trans _ _ _ h₁ h.2))

/-- For $n < 4$, `Deg[Lex]` and `Deg[RevLex]` define the exact same ordering on basis blades. -/
theorem bladeGt_deg_lex_eq_deg_revLex_of_lt_four {n : ℕ} (hn : n < 4) :
    bladeGt (n := n) (.deg, .lex) = bladeGt (n := n) (.deg, .revLex) := by
  ext α β; rw [bladeGt_def, bladeGt_def]; dsimp only
  exact or_congr_right
    ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (baseVecGt_lex_iff_revLex_of_card_eq_of_lt_four hn hc).mp h⟩,
     fun ⟨hc, h⟩ ↦ ⟨hc, (baseVecGt_lex_iff_revLex_of_card_eq_of_lt_four hn hc).mpr h⟩⟩

/-- For $n < 4$, `InvDeg[Lex]` and `InvDeg[RevLex]` define the exact same ordering on basis
blades. -/
theorem bladeGt_invDeg_lex_eq_invDeg_revLex_of_lt_four {n : ℕ} (hn : n < 4) :
    bladeGt (n := n) (.invDeg, .lex) = bladeGt (n := n) (.invDeg, .revLex) := by
  ext α β; rw [bladeGt_def, bladeGt_def]; dsimp only
  exact or_congr_right
    ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (baseVecGt_lex_iff_revLex_of_card_eq_of_lt_four hn hc).mp h⟩,
     fun ⟨hc, h⟩ ↦ ⟨hc, (baseVecGt_lex_iff_revLex_of_card_eq_of_lt_four hn hc).mpr h⟩⟩

/-- In dimension $n < 4$, the twelve `BladeOrder` specifications do not yield twelve distinct
relations on `Finset (Fin n)`. -/
theorem not_injective_bladeGt_of_lt_four {n : ℕ} (hn : n < 4) :
    ¬ Function.Injective (fun ord : BladeOrder ↦ bladeGt (n := n) ord) :=
  fun hinj ↦ BaseBladeOrder.noConfusion
    (Prod.mk.inj (hinj (bladeGt_deg_lex_eq_deg_revLex_of_lt_four hn))).2

private lemma bladeIndexVec_map_castLE_lt {m n : ℕ} (h : m ≤ n) (s : Finset (Fin m))
    {j : Fin n} (hj : (j : ℕ) < m) :
    bladeIndexVec (s.map ⟨Fin.castLE h, Fin.castLE_injective h⟩) j =
      bladeIndexVec s ⟨j, hj⟩ := by
  have hmem : j ∈ s.map ⟨Fin.castLE h, Fin.castLE_injective h⟩ ↔ (⟨j, hj⟩ : Fin m) ∈ s := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨a, ha, haj⟩ ↦ ?_, fun hj' ↦ ⟨⟨j, hj⟩, hj', by ext; rfl⟩⟩
    have haEq : a = ⟨j, hj⟩ := by ext; simpa using congr_arg Fin.val haj
    rwa [← haEq]
  simp [bladeIndexVec_apply, hmem]

private lemma bladeIndexVec_map_castLE_ge {m n : ℕ} (h : m ≤ n) (s : Finset (Fin m))
    {j : Fin n} (hj : m ≤ (j : ℕ)) :
    bladeIndexVec (s.map ⟨Fin.castLE h, Fin.castLE_injective h⟩) j = 0 := by
  have hmem : j ∉ s.map ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro a _ hja; have := a.isLt; have : (a : ℕ) = (j : ℕ) := by simpa using congr_arg Fin.val hja
    omega
  simp [bladeIndexVec_apply, hmem]

private lemma baseVecGt_bladeIndexVec_map_castLE {m n : ℕ} (h : m ≤ n) (mode : BaseBladeOrder)
    (α β : Finset (Fin m)) :
    baseVecGt mode (bladeIndexVec (α.map ⟨Fin.castLE h, Fin.castLE_injective h⟩))
        (bladeIndexVec (β.map ⟨Fin.castLE h, Fin.castLE_injective h⟩)) ↔
      baseVecGt mode (bladeIndexVec α) (bladeIndexVec β) := by
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hlt_m : ∀ {s t : Finset (Fin m)} {i : Fin n},
      bladeIndexVec (t.map emb) i < bladeIndexVec (s.map emb) i → (i : ℕ) < m := by
    intro s t i hi; by_contra hge; rw [not_lt] at hge
    rw [bladeIndexVec_map_castLE_ge h s hge, bladeIndexVec_map_castLE_ge h t hge] at hi
    exact lt_irrefl 0 hi
  have hlex : ∀ s t : Finset (Fin m),
      baseVecGt .lex (bladeIndexVec (s.map emb)) (bladeIndexVec (t.map emb)) ↔
        baseVecGt .lex (bladeIndexVec s) (bladeIndexVec t) := fun s t ↦ by
    rw [baseVecGt_lex_iff, baseVecGt_lex_iff]
    refine ⟨fun ⟨i, hi_eq, hi_lt⟩ ↦ ?_, fun ⟨i, hi_eq, hi_lt⟩ ↦ ⟨Fin.castLE h i, ?_, ?_⟩⟩
    · have him := hlt_m hi_lt
      refine ⟨⟨i, him⟩, fun j hj ↦ ?_, ?_⟩
      · have := hi_eq (Fin.castLE h j) hj
        rwa [bladeIndexVec_map_castLE_lt h s j.isLt, bladeIndexVec_map_castLE_lt h t j.isLt] at this
      · rwa [bladeIndexVec_map_castLE_lt h s him, bladeIndexVec_map_castLE_lt h t him] at hi_lt
    · intro j hj; have hjm : (j : ℕ) < m := lt_trans hj i.isLt
      rw [bladeIndexVec_map_castLE_lt h s hjm, bladeIndexVec_map_castLE_lt h t hjm]
      exact hi_eq ⟨j, hjm⟩ hj
    · rw [bladeIndexVec_map_castLE_lt h s i.isLt, bladeIndexVec_map_castLE_lt h t i.isLt]
      exact hi_lt
  have hinvLex : ∀ s t : Finset (Fin m),
      baseVecGt .invLex (bladeIndexVec (s.map emb)) (bladeIndexVec (t.map emb)) ↔
        baseVecGt .invLex (bladeIndexVec s) (bladeIndexVec t) := fun s t ↦ by
    rw [baseVecGt_invLex_iff, baseVecGt_invLex_iff]
    refine ⟨fun ⟨i, hi_eq, hi_lt⟩ ↦ ?_, fun ⟨i, hi_eq, hi_lt⟩ ↦ ⟨Fin.castLE h i, ?_, ?_⟩⟩
    · have him := hlt_m hi_lt
      refine ⟨⟨i, him⟩, fun j hj ↦ ?_, ?_⟩
      · have := hi_eq (Fin.castLE h j) hj
        rwa [bladeIndexVec_map_castLE_lt h s j.isLt, bladeIndexVec_map_castLE_lt h t j.isLt] at this
      · rwa [bladeIndexVec_map_castLE_lt h s him, bladeIndexVec_map_castLE_lt h t him] at hi_lt
    · intro j hj; by_cases hjm : (j : ℕ) < m
      · rw [bladeIndexVec_map_castLE_lt h s hjm, bladeIndexVec_map_castLE_lt h t hjm]
        exact hi_eq ⟨j, hjm⟩ hj
      · rw [not_lt] at hjm
        rw [bladeIndexVec_map_castLE_ge h s hjm, bladeIndexVec_map_castLE_ge h t hjm]
    · rw [bladeIndexVec_map_castLE_lt h s i.isLt, bladeIndexVec_map_castLE_lt h t i.isLt]
      exact hi_lt
  cases mode with
  | lex => exact hlex α β
  | invLex => exact hinvLex α β
  | revLex =>
      rw [baseVecGt_revLex_iff_invLex_flip, baseVecGt_revLex_iff_invLex_flip]; exact hinvLex β α
  | invRevLex =>
      rw [baseVecGt_invRevLex_iff_lex_flip, baseVecGt_invRevLex_iff_lex_flip]; exact hlex β α

private def bladeOrderCode (ord : BladeOrder) : ℕ :=
  (if bladeGtBool (n := 4) ord ∅ {0} then 1 else 0) +
  (if bladeGtBool (n := 4) ord {0, 1} {0, 2, 3} then 2 else 0) +
  (if bladeGtBool (n := 4) ord {3} {0, 1} then 4 else 0) +
  (if bladeGtBool (n := 4) ord {0, 3} {1, 2} then 8 else 0) +
  (if bladeGtBool (n := 4) ord {0, 1} {0, 2} then 16 else 0)

private def expectedBladeCode : BladeOrder → ℕ
  | (.plain, .lex) => 26     | (.plain, .invLex) => 12
  | (.plain, .revLex) => 19  | (.plain, .invRevLex) => 5
  | (.deg, .lex) => 24       | (.deg, .invLex) => 8
  | (.deg, .revLex) => 16    | (.deg, .invRevLex) => 0
  | (.invDeg, .lex) => 31    | (.invDeg, .invLex) => 15
  | (.invDeg, .revLex) => 23 | (.invDeg, .invRevLex) => 7

private lemma bladeOrderCode_eq (ord : BladeOrder) :
    bladeOrderCode ord = expectedBladeCode ord := by
  rcases ord with ⟨_ | _ | _, _ | _ | _ | _⟩ <;> rfl

/-- For every dimension $n \ge 4$, all twelve `BladeOrder` specifications define pairwise distinct
relations on `Finset (Fin n)`. -/
theorem bladeGt_injective_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (fun ord : BladeOrder ↦ bladeGt (n := n) ord) := by
  intro o₁ o₂ hEq
  have hEq' : bladeGt (n := n) o₁ = bladeGt (n := n) o₂ := hEq
  have hmap : ∀ ord (α β : Finset (Fin 4)),
      bladeGt ord (α.map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩)
        (β.map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩) ↔ bladeGt ord α β := by
    intro ord α β; rw [bladeGt_def, bladeGt_def, Finset.card_map, Finset.card_map]
    cases ord.1 <;> simp [baseVecGt_bladeIndexVec_map_castLE hn]
  have h4 : ∀ α β : Finset (Fin 4), bladeGtBool o₁ α β = bladeGtBool o₂ α β := fun α β ↦ by
    rw [Bool.eq_iff_iff, bladeGtBool_eq_true_iff, bladeGtBool_eq_true_iff,
      ← hmap o₁ α β, ← hmap o₂ α β, hEq']
  have hcode : expectedBladeCode o₁ = expectedBladeCode o₂ := by
    rw [← bladeOrderCode_eq, ← bladeOrderCode_eq]; simp only [bladeOrderCode, h4]
  rcases o₁ with ⟨_ | _ | _, _ | _ | _ | _⟩ <;>
    rcases o₂ with ⟨_ | _ | _, _ | _ | _ | _⟩ <;>
    first | rfl | (simp [expectedBladeCode] at hcode)

/-- Sharp dimension threshold: the twelve basis-blade orderings are pairwise distinct on
`Finset (Fin n)` if and only if $4 \le n$. -/
theorem injective_bladeGt_iff (n : ℕ) :
    Function.Injective (fun ord : BladeOrder ↦ bladeGt (n := n) ord) ↔ 4 ≤ n :=
  ⟨fun h ↦ not_lt.mp fun hn ↦ not_injective_bladeGt_of_lt_four hn h, bladeGt_injective_of_four_le⟩

/-! ### Canonical sorted blade lists and all twelve explicit $n = 4$ examples -/

private def bladeGe {n : ℕ} (ord : BladeOrder) (α β : Finset (Fin n)) : Prop :=
  bladeGt ord α β ∨ α = β

private instance instDecidableRelBladeGe {n : ℕ} (ord : BladeOrder) :
    DecidableRel (bladeGe (n := n) ord) := fun _ _ ↦ instDecidableOr

private instance instIsTransBladeGe {n : ℕ} (ord : BladeOrder) :
    IsTrans (Finset (Fin n)) (bladeGe ord) where
  trans α β γ h₁ h₂ := by
    rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
    · exact Or.inl ((isStrictTotalOrder_bladeGt n ord).trans α β γ h₁ h₂)
    · exact Or.inl h₁
    · exact Or.inl h₂
    · exact Or.inr rfl

private instance instAntisymmBladeGe {n : ℕ} (ord : BladeOrder) :
    Std.Antisymm (bladeGe (n := n) ord) where
  antisymm α β h₁ h₂ := h₁.elim (fun h₁ ↦ h₂.elim (fun h₂ ↦ False.elim
    ((isStrictTotalOrder_bladeGt n ord).irrefl α
      ((isStrictTotalOrder_bladeGt n ord).trans α β α h₁ h₂))) Eq.symm) id

private instance instTotalBladeGe {n : ℕ} (ord : BladeOrder) :
    Std.Total (bladeGe (n := n) ord) where
  total α β :=
    if h₁ : bladeGt ord α β then Or.inl (Or.inl h₁)
    else if h₂ : bladeGt ord β α then Or.inr (Or.inl h₂)
    else Or.inl (Or.inr ((isStrictTotalOrder_bladeGt n ord).trichotomous α β h₁ h₂))

/-- The canonical list of all $2^n$ basis blade index sets in `Finset (Fin n)` sorted in strictly
decreasing `bladeGt ord` order. -/
def sortedBlades (n : ℕ) (ord : BladeOrder) : List (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).sort (bladeGe ord)

/-- `sortedBlades n ord` contains no duplicate basis blades. -/
theorem sortedBlades_nodup (n : ℕ) (ord : BladeOrder) : (sortedBlades n ord).Nodup :=
  Finset.sort_nodup _ _

/-- Every basis blade `s : Finset (Fin n)` appears in `sortedBlades n ord`. -/
@[simp]
theorem mem_sortedBlades {n : ℕ} (ord : BladeOrder) (s : Finset (Fin n)) :
    s ∈ sortedBlades n ord := (Finset.mem_sort (bladeGe ord)).mpr (Finset.mem_univ s)

/-- `sortedBlades n ord` is pairwise strictly ordered by `bladeGt ord`. -/
theorem sortedBlades_pairwise_bladeGt (n : ℕ) (ord : BladeOrder) :
    (sortedBlades n ord).Pairwise (bladeGt ord) :=
  (List.pairwise_and_iff.mpr ⟨Finset.pairwise_sort _ _, sortedBlades_nodup n ord⟩).imp
    fun ⟨hge, hne⟩ ↦ hge.resolve_right hne

/-- Uniqueness of the sorted basis-blade list: any list of length $2^n$ pairwise ordered by
`bladeGt ord` equals `sortedBlades n ord`. -/
theorem eq_sortedBlades_of_pairwise_of_length {n : ℕ} {ord : BladeOrder}
    {L : List (Finset (Fin n))} (hpair : L.Pairwise (bladeGt ord)) (hlen : L.length = 2 ^ n) :
    L = sortedBlades n ord := by
  have hsto := isStrictTotalOrder_bladeGt n ord
  have hnd : L.Nodup := @List.Pairwise.imp _ (bladeGt ord) (· ≠ ·)
    (fun {α β} h hEq ↦ hsto.irrefl α (hEq ▸ h)) L hpair
  have hcard : L.toFinset.card = Fintype.card (Finset (Fin n)) := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_finset, Fintype.card_fin]
  rw [sortedBlades, ← Finset.eq_univ_of_card L.toFinset hcard,
    (List.toFinset_sort (bladeGe ord) hnd).mpr (hpair.imp Or.inl)]

private def checkBladeChain {n : ℕ} (ord : BladeOrder) : List (Finset (Fin n)) → Bool
  | [] | [_] => true
  | a :: b :: rest => bladeGtBool ord a b && checkBladeChain ord (b :: rest)

private lemma pairwise_bladeGt_of_checkBladeChain {n : ℕ} {ord : BladeOrder} :
    ∀ {L : List (Finset (Fin n))}, checkBladeChain ord L = true → L.Pairwise (bladeGt ord)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      rw [checkBladeChain, Bool.and_eq_true, bladeGtBool_eq_true_iff] at h
      have ih := pairwise_bladeGt_of_checkBladeChain h.2
      exact List.pairwise_cons.mpr ⟨fun c hc ↦ (List.mem_cons.mp hc).elim (fun hcb ↦ hcb ▸ h.1)
        fun hc' ↦ (isStrictTotalOrder_bladeGt n ord).trans a b c h.1
          ((List.pairwise_cons.mp ih).1 c hc'), ih⟩

/-- Explicit 16-element `Lex`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_lex : sortedBlades 4 (.plain, .lex) =
    [{0, 1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 1}, {0, 2, 3}, {0, 2}, {0, 3}, {0},
     {1, 2, 3}, {1, 2}, {1, 3}, {1}, {2, 3}, {2}, {3}, ∅] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `InvLex`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_invLex : sortedBlades 4 (.plain, .invLex) =
    [{0, 1, 2, 3}, {1, 2, 3}, {0, 2, 3}, {2, 3}, {0, 1, 3}, {1, 3}, {0, 3}, {3},
     {0, 1, 2}, {1, 2}, {0, 2}, {2}, {0, 1}, {1}, {0}, ∅] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `RevLex`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_revLex : sortedBlades 4 (.plain, .revLex) =
    [∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2},
     {3}, {0, 3}, {1, 3}, {0, 1, 3}, {2, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `InvRevLex`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_invRevLex : sortedBlades 4 (.plain, .invRevLex) =
    [∅, {3}, {2}, {2, 3}, {1}, {1, 3}, {1, 2}, {1, 2, 3},
     {0}, {0, 3}, {0, 2}, {0, 2, 3}, {0, 1}, {0, 1, 3}, {0, 1, 2}, {0, 1, 2, 3}] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `Deg[Lex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_deg_lex : sortedBlades 4 (.deg, .lex) =
    [{0, 1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
     {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0}, {1}, {2}, {3}, ∅] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `Deg[InvLex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_deg_invLex : sortedBlades 4 (.deg, .invLex) =
    [{0, 1, 2, 3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2},
     {2, 3}, {1, 3}, {0, 3}, {1, 2}, {0, 2}, {0, 1}, {3}, {2}, {1}, {0}, ∅] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `Deg[RevLex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_deg_revLex : sortedBlades 4 (.deg, .revLex) =
    [{0, 1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
     {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0}, {1}, {2}, {3}, ∅] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `Deg[InvRevLex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_deg_invRevLex : sortedBlades 4 (.deg, .invRevLex) =
    [{0, 1, 2, 3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2},
     {2, 3}, {1, 3}, {1, 2}, {0, 3}, {0, 2}, {0, 1}, {3}, {2}, {1}, {0}, ∅] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `InvDeg[Lex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_invDeg_lex : sortedBlades 4 (.invDeg, .lex) =
    [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
     {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `InvDeg[InvLex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_invDeg_invLex : sortedBlades 4 (.invDeg, .invLex) =
    [∅, {3}, {2}, {1}, {0}, {2, 3}, {1, 3}, {0, 3}, {1, 2}, {0, 2}, {0, 1},
     {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, {0, 1, 2, 3}] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `InvDeg[RevLex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_invDeg_revLex : sortedBlades 4 (.invDeg, .revLex) =
    [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3},
     {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-- Explicit 16-element `InvDeg[InvRevLex]`-sorted blade list in dimension $n = 4$. -/
theorem sortedBlades_four_invDeg_invRevLex : sortedBlades 4 (.invDeg, .invRevLex) =
    [∅, {3}, {2}, {1}, {0}, {2, 3}, {1, 3}, {1, 2}, {0, 3}, {0, 2}, {0, 1},
     {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, {0, 1, 2, 3}] :=
  (eq_sortedBlades_of_pairwise_of_length (pairwise_bladeGt_of_checkBladeChain rfl) rfl).symm

/-! ### Gröbner-basis monomial order admissibility -/

private lemma monomialGt_add_right {n : ℕ} (ord : BladeOrder) (a b c : Fin n → ℕ) :
    monomialGt ord (a + c) (b + c) ↔ monomialGt ord a b := by
  have hbase : baseVecGt ord.2 (fun i ↦ (((a + c) i : ℕ) : ℤ))
      (fun i ↦ (((b + c) i : ℕ) : ℤ)) ↔
      baseVecGt ord.2 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) := by
    rw [baseVecGt_def, baseVecGt_def]
    have hd : (fun i : Fin n ↦ (((a + c) i : ℕ) : ℤ) - (((b + c) i : ℕ) : ℤ)) =
        fun i ↦ (a i : ℤ) - (b i : ℤ) := by ext i; simp only [Pi.add_apply, Nat.cast_add]; ring
    rw [hd]
  have hs : ∀ x : Fin n → ℕ,
      (∑ i, (((x + c) i : ℕ) : ℤ)) = (∑ i, (x i : ℤ)) + ∑ i, (c i : ℤ) :=
    fun x ↦ by simp [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  rw [monomialGt_def, monomialGt_def, gradedVecGt_def, gradedVecGt_def, hs a, hs b, hbase]
  cases ord.1 <;> simp

private lemma single_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (Pi.single ⟨0, hn⟩ 1 : Fin n → ℕ) ≠ 0 := by
  intro h; have := congr_fun h ⟨0, hn⟩; simp at this

/-- For $1 \le n$, `RevLex` is not an admissible Gröbner-basis monomial order because $x_1 < 1$. -/
theorem not_isAdmissibleMonomialOrder_revLex {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAdmissibleMonomialOrder (monomialGt (n := n) (.plain, .revLex)) := by
  rw [isAdmissibleMonomialOrder_iff]; rintro ⟨_, hpos, _⟩
  let a : Fin n → ℕ := Pi.single ⟨0, hn⟩ 1
  have hgt := hpos a (single_zero_ne_zero hn)
  rw [monomialGt_def, gradedVecGt_def, baseVecGt_revLex_iff] at hgt
  rcases hgt with ⟨i, _, hi⟩
  have := Nat.cast_nonneg (α := ℤ) (a i)
  simp only [Pi.zero_apply, Nat.cast_zero] at hi; omega

/-- For $1 \le n$, `InvRevLex` is not an admissible Gröbner-basis monomial order because
$x_1 < 1$. -/
theorem not_isAdmissibleMonomialOrder_invRevLex {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAdmissibleMonomialOrder (monomialGt (n := n) (.plain, .invRevLex)) := by
  rw [isAdmissibleMonomialOrder_iff]; rintro ⟨_, hpos, _⟩
  let a : Fin n → ℕ := Pi.single ⟨0, hn⟩ 1
  have hgt := hpos a (single_zero_ne_zero hn)
  rw [monomialGt_def, gradedVecGt_def, baseVecGt_invRevLex_iff] at hgt
  rcases hgt with ⟨i, _, hi⟩
  have := Nat.cast_nonneg (α := ℤ) (a i)
  simp only [Pi.zero_apply, Nat.cast_zero] at hi; omega

/-- For $1 \le n$ and every base ordering `b`, `InvDeg[b]` is not an admissible Gröbner-basis
monomial order because positive-degree monomials sit below $1$. -/
theorem not_isAdmissibleMonomialOrder_invDeg {n : ℕ} (hn : 1 ≤ n) (b : BaseBladeOrder) :
    ¬ IsAdmissibleMonomialOrder (monomialGt (n := n) (.invDeg, b)) := by
  rw [isAdmissibleMonomialOrder_iff]; rintro ⟨_, hpos, _⟩
  let e₀ : Fin n := ⟨0, hn⟩
  let a : Fin n → ℕ := Pi.single e₀ 1
  have hgt := hpos a (single_zero_ne_zero hn)
  rw [monomialGt_def, gradedVecGt_def] at hgt
  have hsum : (∑ i : Fin n, (a i : ℤ)) = 1 := by
    rw [Finset.sum_eq_single e₀]
    · simp [a]
    · intro j _ hj; simp [a, Pi.single_eq_of_ne hj]
    · intro h; exact False.elim (h (Finset.mem_univ e₀))
  simp only [hsum, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero] at hgt; omega

/-- Complete characterization of Gröbner-basis monomial order admissibility among the twelve
orderings in dimension $n \ge 1$: `monomialGt ord` is admissible if and only if `ord` is `Lex`,
`InvLex`, or `Deg[b]` for any base ordering `b`. -/
theorem isAdmissibleMonomialOrder_monomialGt_iff {n : ℕ} (hn : 1 ≤ n) (ord : BladeOrder) :
    IsAdmissibleMonomialOrder (monomialGt (n := n) ord) ↔
      ord = (.plain, .lex) ∨ ord = (.plain, .invLex) ∨ ord.1 = .deg := by
  refine ⟨fun hadm ↦ ?_, fun hord ↦ ?_⟩
  · rcases ord with ⟨_ | _ | _, b⟩
    · cases b with
      | lex => exact Or.inl rfl
      | invLex => exact Or.inr (Or.inl rfl)
      | revLex => exact False.elim (not_isAdmissibleMonomialOrder_revLex hn hadm)
      | invRevLex => exact False.elim (not_isAdmissibleMonomialOrder_invRevLex hn hadm)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (not_isAdmissibleMonomialOrder_invDeg hn b hadm)
  · rw [isAdmissibleMonomialOrder_iff]
    refine ⟨isStrictTotalOrder_monomialGt n ord, fun a ha ↦ ?_,
      fun a b c hgt ↦ (monomialGt_add_right ord a b c).mpr hgt⟩
    have ⟨k, hk⟩ : ∃ k : Fin n, a k ≠ 0 := Function.ne_iff.mp ha
    let s : Finset (Fin n) := Finset.univ.filter fun j ↦ a j ≠ 0
    have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rcases hord with rfl | rfl | hdeg
    · rw [monomialGt_def, gradedVecGt_def, baseVecGt_lex_iff]
      have hi : a (s.min' hs) ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
      refine ⟨s.min' hs, fun j hj ↦ ?_, by simp; omega⟩
      have hj0 : a j = 0 := by_contra fun hja ↦
        not_le_of_gt hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja⟩))
      simp [hj0]
    · rw [monomialGt_def, gradedVecGt_def, baseVecGt_invLex_iff]
      have hi : a (s.max' hs) ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      refine ⟨s.max' hs, fun j hj ↦ ?_, by simp; omega⟩
      have hj0 : a j = 0 := by_contra fun hja ↦
        not_le_of_gt hj (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja⟩))
      simp [hj0]
    · rcases ord with ⟨d, b⟩; cases hdeg; rw [monomialGt_def, gradedVecGt_def]; left
      have hk_pos : (0 : ℤ) < (a k : ℤ) := by omega
      have hk_le : (a k : ℤ) ≤ ∑ i : Fin n, (a i : ℤ) :=
        Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (a i)) (Finset.mem_univ k)
      simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero]
      exact hk_pos.trans_le hk_le

/-! ### Worked example: comparison of $\mathbf{e}_{12}$ and $\mathbf{e}_{134}$ in dimension $4$ -/

/-- Vector difference $\{1, 2, 0, 0\} - \{1, 0, 3, 4\} = \{0, 2, -3, -4\}$ between the blade index
vectors of $\mathbf{e}_{12}$ and $\mathbf{e}_{134}$. -/
theorem bladeIndexVec_e12_sub_e134 :
    bladeIndexVec ({0, 1} : Finset (Fin 4)) - bladeIndexVec ({0, 2, 3} : Finset (Fin 4)) =
      ![0, 2, -3, -4] := by
  ext i; fin_cases i <;> simp

/-- Relative ordering of $\mathbf{e}_{12}$ (`{0, 1}`) and $\mathbf{e}_{134}$ (`{0, 2, 3}`) across
all twelve basis-blade orderings in dimension $4$. -/
theorem example_e12_vs_e134_comparisons :
    bladeGt (n := 4) (.plain, .lex) {0, 1} {0, 2, 3} ∧
      bladeGt (n := 4) (.plain, .invLex) {0, 2, 3} {0, 1} ∧
      bladeGt (n := 4) (.plain, .revLex) {0, 1} {0, 2, 3} ∧
      bladeGt (n := 4) (.plain, .invRevLex) {0, 2, 3} {0, 1} ∧
      (∀ b : BaseBladeOrder, bladeGt (n := 4) (.deg, b) {0, 2, 3} {0, 1}) ∧
      (∀ b : BaseBladeOrder, bladeGt (n := 4) (.invDeg, b) {0, 1} {0, 2, 3}) := by
  decide

end Papers.arxiv_2412_14677

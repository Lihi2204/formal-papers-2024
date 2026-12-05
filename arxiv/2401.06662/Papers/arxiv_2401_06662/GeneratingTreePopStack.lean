module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v2), https://arxiv.org/abs/2401.06662v2,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.GeneratingTree210
public import Papers.arxiv_2401_06662.PopStack

/-!
# Generating Trees for Pop-Stack Sortable Inversion Sequences (Unbounded and Depth `2`)

Formalizes the generating trees and succession rules in Subsections 4.2 and
4.3 of Mansour, Skogman, and Smith, *Sorting inversion sequences*
(`arXiv:2401.06662v2`), under standard Lean axioms:
1. Subsection 4.2: the three-label generating tree (root `a_1 = 0`, `a_m = 0^m`, `b_{m,j} = 0^m j`,
   `c_{m,j} = 0^m j(j-1)`) and succession rules for pop-stack sortable inversion sequences
   `𝐈_n(120, 201, 1010)`.
2. Subsection 4.3: the three-label generating tree (root `a_1 = 0`, `a_m = 0^m`, `b_{m,j} = 0^m j`,
   `c_m = 0^m 10`) and succession rules for depth-`2` pop-stack sortable inversion sequences
   `𝐈_n(120, 201, 210, 1010)`.

The corresponding catalytic power-series equations and initial enumeration tables are proved in
`Papers.arxiv_2401_06662.GeneratingFunctionPopStack`.

## Main declarations

- **Subsection 4.2 (`𝐈_n(120, 201, 1010)`)**: `patPop`, `gtC`, `gtA_mem_invSeqClass_patPop`,
  `gtB_mem_invSeqClass_patPop`, `gtC_mem_invSeqClass_patPop`, `subtreeIso_pop_gtB_append_lt`,
  `subtreeIso_pop_gtB_append_eq`, `subtreeIso_pop_gtB_append_gt`, `subtreeIso_pop_gtC_append_lt`,
  `subtreeIso_pop_gtC_append_eq`, `subtreeIso_pop_gtC_append_gt`, `succession_rule_pop_gtA`,
  `succession_rule_pop_gtB`, `succession_rule_pop_gtC`.
- **Subsection 4.3 (`𝐈_n(120, 201, 210, 1010)`)**: `patPopD2`, `gtCD2`,
  `gtA_mem_invSeqClass_patPopD2`, `gtB_mem_invSeqClass_patPopD2`,
  `gtCD2_mem_invSeqClass_patPopD2`, `subtreeIso_popD2_gtB_append_lt`,
  `subtreeIso_popD2_gtB_append_eq`, `subtreeIso_popD2_gtB_append_gt`,
  `subtreeIso_popD2_gtCD2_append_zero`, `subtreeIso_popD2_gtCD2_append_one`,
  `subtreeIso_popD2_gtCD2_append_gt`, `succession_rule_popD2_gtA`, `succession_rule_popD2_gtB`,
  `succession_rule_popD2_gtCD2`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v2):
- Section 4.2, lines 840–858: `patPop`, `gtC`, `succession_rule_pop_gtA`,
  `succession_rule_pop_gtB`, `succession_rule_pop_gtC`.
- Section 4.3, lines 872–889: `patPopD2`, `gtCD2`,
  `succession_rule_popD2_gtA`, `succession_rule_popD2_gtB`, `succession_rule_popD2_gtCD2`
  (note: `InvSeqFinal.tex:884` writes `T_P(c_{m+1+j})` in an intermediate proof sentence, whereas
  both the displayed rule on line 877 and the concluding sentence on line 886 state the true label
  `c_{m+1-j}`, proved in `subtreeIso_popD2_gtB_append_lt`).

## Formalization Notes

None in displayed mathematical statements (`InvSeqFinal.tex:884` writes `T_P(c_{m+1+j})` for
`T_P(c_{m+1-j})` in an intermediate proof sentence, whereas the displayed rule at line 877 and
concluding sentence at line 886 state the true label `c_{m+1-j}`, proved in
`subtreeIso_popD2_gtB_append_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Pattern sets `patPop` and `patPopD2`, tree labels, and master avoidance lemmas -/

/-- Pattern basis `{120, 201, 1010}` characterizing pop-stack sortable inversion sequences. -/
def patPop : Finset (List ℕ) := {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]}

theorem patPop_def : patPop = {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0]} := rfl

@[simp, grind =] theorem mem_patPop_iff {p : List ℕ} :
    p ∈ patPop ↔ p = [1, 2, 0] ∨ p = [2, 0, 1] ∨ p = [1, 0, 1, 0] := by simp [patPop]

/-- Avoidance of `patPop` unpacked into `[1, 2, 0]`, `[2, 0, 1]`, and `[1, 0, 1, 0]`. -/
theorem avoids_patPop_iff {w : List ℕ} :
    (∀ p ∈ patPop, WordAvoids w p) ↔
      WordAvoids w [1, 2, 0] ∧ WordAvoids w [2, 0, 1] ∧ WordAvoids w [1, 0, 1, 0] := by simp

/-- Pattern basis `{120, 201, 210, 1010}` characterizing depth-`2` pop-stack sortable inversion
sequences. -/
def patPopD2 : Finset (List ℕ) := {[1, 2, 0], [2, 0, 1], [2, 1, 0], [1, 0, 1, 0]}

theorem patPopD2_def : patPopD2 = {[1, 2, 0], [2, 0, 1], [2, 1, 0], [1, 0, 1, 0]} := rfl

@[simp, grind =] theorem mem_patPopD2_iff {p : List ℕ} :
    p ∈ patPopD2 ↔ p = [1, 2, 0] ∨ p = [2, 0, 1] ∨ p = [2, 1, 0] ∨ p = [1, 0, 1, 0] := by
  simp [patPopD2]

/-- Avoidance of `patPopD2` unpacked into `[1, 2, 0]`, `[2, 0, 1]`, `[2, 1, 0]`, and
`[1, 0, 1, 0]`. -/
theorem avoids_patPopD2_iff {w : List ℕ} :
    (∀ p ∈ patPopD2, WordAvoids w p) ↔
      WordAvoids w [1, 2, 0] ∧ WordAvoids w [2, 0, 1] ∧
        WordAvoids w [2, 1, 0] ∧ WordAvoids w [1, 0, 1, 0] := by simp

/-- Inclusion of `patPop` into `patPopD2`. -/
theorem patPop_subset_patPopD2 : patPop ⊆ patPopD2 := by
  intro p hp; rcases mem_patPop_iff.mp hp with rfl | rfl | rfl <;> simp

/-- Generating-tree label `c_{m, j} = 0^m j (j - 1)` for Subsection 4.2. -/
def gtC (m j : ℕ) : List ℕ := List.replicate m 0 ++ [j, j - 1]

theorem gtC_def (m j : ℕ) : gtC m j = List.replicate m 0 ++ [j, j - 1] := rfl

@[simp, grind =] theorem length_gtC (m j : ℕ) : (gtC m j).length = m + 2 := by simp [gtC]

/-- Generating-tree label `c_m = 0^m 1 0` for Subsection 4.3. -/
def gtCD2 (m : ℕ) : List ℕ := List.replicate m 0 ++ [1, 0]

theorem gtCD2_def (m : ℕ) : gtCD2 m = List.replicate m 0 ++ [1, 0] := rfl

@[simp, grind =] theorem length_gtCD2 (m : ℕ) : (gtCD2 m).length = m + 2 := by simp [gtCD2]

/-- Identification `c_m = c_{m, 1}` between the depth-`2` and unbounded `c`-labels. -/
theorem gtCD2_eq_gtC_one (m : ℕ) : gtCD2 m = gtC m 1 := rfl

private lemma patPopD2_head_gt_later {p : List ℕ} (hp : p ∈ patPopD2) :
    ∃ (hp1 : 1 ≤ p.length) (r : ℕ) (hr : r < p.length), 0 < r ∧ p[r]'hr < p[0]'hp1 := by
  rcases mem_patPopD2_iff.mp hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, 2, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2, by decide, by decide, by decide⟩
  · exact ⟨by decide, 1, by decide, by decide, by decide⟩

private lemma patPopD2_adj_ne {p : List ℕ} (hp : p ∈ patPopD2) :
    ∀ (r : ℕ) (hr : r + 1 < p.length), p[r]'(Nat.lt_of_succ_lt hr) ≠ p[r + 1]'hr := by
  intro r hr
  rcases mem_patPopD2_iff.mp hp with rfl | rfl | rfl | rfl <;>
    (simp at hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      simp at hr ⊢)

private lemma getElem_cons_pos_eq {a : ℕ} {u : List ℕ} :
    ∀ {t : ℕ} (ht1 : 1 ≤ t) (ht : t < (a :: u).length),
      (a :: u)[t] = u[t - 1]'(by simp at ht; omega)
  | 0, ht1, _ => by omega
  | _ + 1, _, _ => by simp

private lemma wordAvoids_cons_min_patPopD2 {a : ℕ} {u p : List ℕ} (ha : ∀ x ∈ u, a ≤ x)
    (hp : p ∈ patPopD2) : WordAvoids (a :: u) p ↔ WordAvoids u p := by
  refine ⟨fun h ↦ h.sublist (List.sublist_cons_self a u), fun hu ⟨f, hf, hord⟩ ↦ ?_⟩
  obtain ⟨hp1, r₀, hr_lt, hr_pos, hpr⟩ := patPopD2_head_gt_later hp
  let r : Fin p.length := ⟨r₀, hr_lt⟩
  have hf0_ne : (f ⟨0, hp1⟩).1 ≠ 0 := fun h0 ↦ by
    have hlt := (hord r ⟨0, hp1⟩).mpr hpr
    have hfr_pos : 1 ≤ (f r).1 := by
      have := Fin.lt_def.mp (hf (Fin.lt_def.mpr hr_pos : (⟨0, hp1⟩ : Fin p.length) < r))
      omega
    have hw0 : (a :: u)[(f ⟨0, hp1⟩).1] = a := by simp [h0]
    have hmem_u : (a :: u)[(f r).1] ∈ u := by
      rw [getElem_cons_pos_eq hfr_pos (f r).isLt]
      exact List.getElem_mem _
    have := ha _ hmem_u; omega
  have hpos : ∀ i : Fin p.length, 1 ≤ (f i).1 := fun i ↦ by
    have := Fin.le_def.mp (hf.monotone (Fin.le_def.mpr (Nat.zero_le i.1) :
      (⟨0, hp1⟩ : Fin p.length) ≤ i))
    omega
  have hsub_lt : ∀ i : Fin p.length, (f i).1 - 1 < u.length := fun i ↦ by
    have hlt_i := (f i).isLt; have hp_i := hpos i; simp at hlt_i; omega
  apply hu
  refine ⟨fun i ↦ ⟨(f i).1 - 1, hsub_lt i⟩,
    fun i j hij ↦ by
      have := Fin.lt_def.mp (hf hij); have := hpos i; have := hpos j
      simp only [Fin.lt_def]; omega,
    fun i j ↦ ?_⟩
  have hget : ∀ q : Fin p.length, (a :: u)[(f q).1] = u[(f q).1 - 1]'(hsub_lt q) :=
    fun q ↦ getElem_cons_pos_eq (hpos q) (f q).isLt
  rw [← hget i, ← hget j]; exact hord i j

private lemma avoids_replicate_zero_iff {S : Finset (List ℕ)} (hS : S ⊆ patPopD2) (m : ℕ)
    {u : List ℕ} :
    (∀ p ∈ S, WordAvoids (List.replicate m 0 ++ u) p) ↔ (∀ p ∈ S, WordAvoids u p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact ⟨fun h p hp ↦ (ih.mp fun q hq ↦
        (wordAvoids_cons_min_patPopD2 (fun _ _ ↦ Nat.zero_le _) (hS hq)).mp (h q hq)) p hp,
      fun h p hp ↦
        (wordAvoids_cons_min_patPopD2 (fun _ _ ↦ Nat.zero_le _) (hS hp)).mpr (ih.mpr h p hp)⟩

private lemma wordAvoids_dup_patPopD2 {v₁ v₂ : List ℕ} {x : ℕ} {p : List ℕ} (hp : p ∈ patPopD2) :
    WordAvoids (v₁ ++ x :: x :: v₂) p ↔ WordAvoids (v₁ ++ x :: v₂) p := by
  refine ⟨fun h ↦ h.sublist (List.Sublist.append (.refl v₁) (List.sublist_cons_self x (x :: v₂))),
    fun h ⟨f, hf, hord⟩ ↦ ?_⟩
  have hadj := patPopD2_adj_ne hp
  let idxMap : ℕ → ℕ := fun t ↦ if t ≤ v₁.length then t else t - 1
  have hlt_map : ∀ t, t < (v₁ ++ x :: x :: v₂).length → idxMap t < (v₁ ++ x :: v₂).length := by
    intro t ht; simp only [idxMap]; simp at ht ⊢; split_ifs <;> omega
  have hval_map : ∀ t (ht : t < (v₁ ++ x :: x :: v₂).length),
      (v₁ ++ x :: v₂)[idxMap t]'(hlt_map t ht) = (v₁ ++ x :: x :: v₂)[t] := by
    intro t ht
    by_cases ht1 : t < v₁.length
    · simp only [idxMap, show t ≤ v₁.length by omega, ↓reduceIte]
      rw [List.getElem_append_left ht1, List.getElem_append_left ht1]
    · by_cases ht2 : t = v₁.length
      · subst ht2; simp [idxMap]
      · by_cases ht3 : t = v₁.length + 1
        · subst ht3
          simp only [idxMap, show ¬ v₁.length + 1 ≤ v₁.length by omega, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [List.getElem_append_right le_rfl, List.getElem_append_right (by omega)]
          simp
        · simp only [idxMap, show ¬ t ≤ v₁.length by omega, ↓reduceIte]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          obtain ⟨d, hd1, hd2⟩ : ∃ d, t - 1 - v₁.length = d + 1 ∧ t - v₁.length = d + 2 :=
            ⟨t - v₁.length - 2, by omega, by omega⟩
          simp [hd1, hd2]
  apply h
  refine ⟨fun i ↦ ⟨idxMap (f i).1, hlt_map (f i).1 (f i).isLt⟩, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hlt_f := Fin.lt_def.mp (hf hij)
    have hnot_both : ¬ ((f i).1 = v₁.length ∧ (f j).1 = v₁.length + 1) := by
      rintro ⟨hfi, hfj⟩
      have hj_eq : j.1 = i.1 + 1 := by
        by_contra hne
        have hij_lt : i.1 + 1 < j.1 := by have : i.1 < j.1 := hij; omega
        have hi1 := Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self i.1) :
          i < ⟨i.1 + 1, lt_trans hij_lt j.isLt⟩))
        have hj1 := Fin.lt_def.mp (hf (Fin.lt_def.mpr hij_lt :
          (⟨i.1 + 1, lt_trans hij_lt j.isLt⟩ : Fin p.length) < j))
        omega
      have hw_eq : (v₁ ++ x :: x :: v₂)[(f i).1] = (v₁ ++ x :: x :: v₂)[(f j).1] := by
        rw [← hval_map (f i).1 (f i).isLt, ← hval_map (f j).1 (f j).isLt]
        congr 1; simp [idxMap, hfi, hfj]
      have hp_ne : p[i.1] ≠ p[j.1] := by
        have := hadj i.1 (hj_eq ▸ j.isLt)
        simpa [hj_eq] using this
      rcases lt_or_gt_of_ne hp_ne with hlt_p | hlt_p
      · have := (hord i j).mpr hlt_p; omega
      · have := (hord j i).mpr hlt_p; omega
    simp only [Fin.lt_def, idxMap]; split_ifs <;> omega
  · rw [hval_map (f i).1 (f i).isLt, hval_map (f j).1 (f j).isLt]; exact hord i j

private lemma idxSkip1_lt_len {a b : ℕ} {u : List ℕ} {n : ℕ} (hn : n < (a :: b :: u).length) :
    (if n = 0 then 0 else n - 1) < (a :: u).length := by
  split_ifs <;> [simp; (simp at hn ⊢; omega)]

private lemma getElem_idxSkip1_eq {a b : ℕ} {u : List ℕ} :
    ∀ {n : ℕ}, n ≠ 1 → (hn : n < (a :: b :: u).length) →
      (a :: u)[if n = 0 then 0 else n - 1]'(idxSkip1_lt_len hn) = (a :: b :: u)[n]
  | 0, _, _ => by simp
  | 1, hn1, _ => absurd rfl hn1
  | _ + 2, _, _ => by simp

private lemma wordAvoids_skip_unique_pred {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {u : List ℕ}
    (hu : ∀ z ∈ u, j ≤ z) {p : List ℕ} (hp : p ∈ patPopD2) :
    WordAvoids (j :: (j - 1) :: k :: u) p ↔ WordAvoids (j :: k :: u) p := by
  refine ⟨fun h ↦ h.sublist (List.Sublist.cons_cons j (List.sublist_cons_self _ _)), fun h ↦ ?_⟩
  set w := j :: (j - 1) :: k :: u with hw_def
  rintro ⟨f, hf, hord⟩
  have hw_ge : ∀ t (ht : t < w.length), t ≠ 1 → j ≤ w[t] := by
    intro t ht hne
    rcases t with _ | ⟨_ | ⟨_ | r⟩⟩
    · simp [w]
    · exact absurd rfl hne
    · simp [w, hjk]
    · exact hu _ (List.getElem_mem (by simp [w] at ht; omega))
  have hne1 : ∀ i : Fin p.length, (f i).1 ≠ 1 := by
    intro i hi1
    have hval_i : w[(f i).1] = j - 1 := by simp [w, hi1]
    rcases mem_patPopD2_iff.mp hp with rfl | rfl | rfl | rfl
    · have hi_lt : i.1 < 3 := i.isLt
      have h01 := Fin.lt_def.mp (hf (by decide : (0 : Fin 3) < 1))
      have h12 := Fin.lt_def.mp (hf (by decide : (1 : Fin 3) < 2))
      have h20 := (hord 2 0).mpr (by decide)
      have h01_v := (hord 0 1).mpr (by decide)
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
      · have hi : i = 0 := Fin.ext h; subst hi
        have := hw_ge (f 2).1 (f 2).isLt (by omega); omega
      · have hi : i = 1 := Fin.ext h; subst hi
        have := hw_ge (f 0).1 (f 0).isLt (by omega); omega
      · have hi : i = 2 := Fin.ext h; subst hi; omega
    · have hi_lt : i.1 < 3 := i.isLt
      have h01 := Fin.lt_def.mp (hf (by decide : (0 : Fin 3) < 1))
      have h12 := Fin.lt_def.mp (hf (by decide : (1 : Fin 3) < 2))
      have h12_v := (hord 1 2).mpr (by decide)
      have h20_v := (hord 2 0).mpr (by decide)
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
      · have hi : i = 0 := Fin.ext h; subst hi
        have := hw_ge (f 2).1 (f 2).isLt (by omega); omega
      · have hi : i = 1 := Fin.ext h; subst hi
        have hf0 : (f 0).1 = 0 := by omega
        have hw0 : w[(f 0).1] = j := by simp [w, hf0]
        have := hw_ge (f 2).1 (f 2).isLt (by omega); omega
      · have hi : i = 2 := Fin.ext h; subst hi; omega
    · have hi_lt : i.1 < 3 := i.isLt
      have h01 := Fin.lt_def.mp (hf (by decide : (0 : Fin 3) < 1))
      have h12 := Fin.lt_def.mp (hf (by decide : (1 : Fin 3) < 2))
      have h21_v := (hord 2 1).mpr (by decide)
      have h10_v := (hord 1 0).mpr (by decide)
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
      · have hi : i = 0 := Fin.ext h; subst hi
        have := hw_ge (f 2).1 (f 2).isLt (by omega); omega
      · have hi : i = 1 := Fin.ext h; subst hi
        have := hw_ge (f 2).1 (f 2).isLt (by omega); omega
      · have hi : i = 2 := Fin.ext h; subst hi; omega
    · have hi_lt : i.1 < 4 := i.isLt
      have h02_eq : w[(f 0).1] = w[(f 2).1] := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hord 0 2).mp hlt; simp at this
        · have := (hord 2 0).mp hlt; simp at this
      have h13_eq : w[(f 1).1] = w[(f 3).1] := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (hord 1 3).mp hlt; simp at this
        · have := (hord 3 1).mp hlt; simp at this
      have h02_ne : (f 0).1 ≠ (f 2).1 := (Fin.lt_def.mp (hf (by decide : (0 : Fin 4) < 2))).ne
      have h13_ne : (f 1).1 ≠ (f 3).1 := (Fin.lt_def.mp (hf (by decide : (1 : Fin 4) < 3))).ne
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h | h | h | h
      · have hi : i = 0 := Fin.ext h; subst hi
        have := hw_ge (f 2).1 (f 2).isLt (by omega); omega
      · have hi : i = 1 := Fin.ext h; subst hi
        have := hw_ge (f 3).1 (f 3).isLt (by omega); omega
      · have hi : i = 2 := Fin.ext h; subst hi
        have := hw_ge (f 0).1 (f 0).isLt (by omega); omega
      · have hi : i = 3 := Fin.ext h; subst hi
        have := hw_ge (f 1).1 (f 1).isLt (by omega); omega
  apply h
  refine ⟨fun i ↦ ⟨if (f i).1 = 0 then 0 else (f i).1 - 1, idxSkip1_lt_len (f i).isLt⟩,
    fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · have := Fin.lt_def.mp (hf hab); have := hne1 b
    simp only [Fin.lt_def]; split_ifs <;> omega
  · rw [getElem_idxSkip1_eq (hne1 a) (f a).isLt, getElem_idxSkip1_eq (hne1 b) (f b).isLt]
    exact hord a b

private lemma avoids_patPop_of_length_le_two {w : List ℕ} (hw : w.length ≤ 2) :
    ∀ p ∈ patPopD2, WordAvoids w p := fun p hp ↦ wordAvoids_of_length_lt <| by
  rcases mem_patPopD2_iff.mp hp with rfl | rfl | rfl | rfl <;> simp <;> omega

/-! ### 2. Subsection 4.2: Generating tree for `𝐈(120, 201, 1010)` -/

/-- Every label `a_m = 0^m` avoids `patPop`. -/
theorem gtA_avoids_patPop (m : ℕ) : ∀ p ∈ patPop, WordAvoids (gtA m) p := fun p hp ↦ by
  rw [gtA_def, ← List.append_nil (List.replicate m 0)]
  exact (avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := [])).mpr
    (fun q hq ↦ avoids_patPop_of_length_le_two (by simp) q (patPop_subset_patPopD2 hq)) p hp

/-- Every label `b_{m, j} = 0^m j` avoids `patPop`. -/
theorem gtB_avoids_patPop (m j : ℕ) : ∀ p ∈ patPop, WordAvoids (gtB m j) p :=
  (avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := [j])).mpr fun q hq ↦
    avoids_patPop_of_length_le_two (by simp) q (patPop_subset_patPopD2 hq)

/-- Every label `c_{m, j} = 0^m j(j - 1)` avoids `patPop`. -/
theorem gtC_avoids_patPop (m j : ℕ) : ∀ p ∈ patPop, WordAvoids (gtC m j) p :=
  (avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := [j, j - 1])).mpr fun q hq ↦
    avoids_patPop_of_length_le_two (by simp) q (patPop_subset_patPopD2 hq)

/-- Every label `a_m = 0^m` belongs to `𝐈(120, 201, 1010)`. -/
theorem gtA_mem_invSeqClass_patPop (m : ℕ) : gtA m ∈ invSeqClass (patPop : Set (List ℕ)) :=
  mem_invSeqClass.mpr ⟨isInversionSeq_replicate_zero m, gtA_avoids_patPop m⟩

/-- Every label `b_{m, j} = 0^m j` with `j ≤ m` belongs to `𝐈(120, 201, 1010)`. -/
theorem gtB_mem_invSeqClass_patPop {m j : ℕ} (hjm : j ≤ m) :
    gtB m j ∈ invSeqClass (patPop : Set (List ℕ)) := by
  refine mem_invSeqClass.mpr ⟨?_, gtB_avoids_patPop m j⟩
  rw [gtB_def, isInversionSeq_append_singleton_iff]
  exact ⟨isInversionSeq_replicate_zero m, by simpa⟩

/-- Every label `c_{m, j} = 0^m j(j - 1)` with `j ≤ m` belongs to `𝐈(120, 201, 1010)`. -/
theorem gtC_mem_invSeqClass_patPop {m j : ℕ} (hjm : j ≤ m) :
    gtC m j ∈ invSeqClass (patPop : Set (List ℕ)) := by
  refine mem_invSeqClass.mpr ⟨?_, gtC_avoids_patPop m j⟩
  rw [gtC_def, show [j, j - 1] = [j] ++ [j - 1] from rfl, ← List.append_assoc,
    isInversionSeq_append_singleton_iff, isInversionSeq_append_singleton_iff]
  exact ⟨⟨isInversionSeq_replicate_zero m, by simpa⟩, by simp; omega⟩

private lemma gtB_append_avoids_patPop (m j k : ℕ) :
    ∀ p ∈ patPop, WordAvoids (gtB m j ++ [k]) p := by
  rw [gtB_def, List.append_assoc]
  exact (avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := [j, k])).mpr fun q hq ↦
    avoids_patPop_of_length_le_two (by simp) q (patPop_subset_patPopD2 hq)

private lemma gtC_append_avoids_patPop (m j k : ℕ) :
    ∀ p ∈ patPop, WordAvoids (gtC m j ++ [k]) p := by
  rw [gtC_def, List.append_assoc]
  refine (avoids_replicate_zero_iff patPop_subset_patPopD2 m
    (u := [j, j - 1, k])).mpr fun q hq ↦ ?_
  rcases mem_patPop_iff.mp hq with rfl | rfl | rfl
  · rw [wordAvoids_120_iff]
    intro a b c hab hbc hc ⟨hca, hab_v⟩
    have ha0 : a = 0 := by simp at hc; omega
    have hb1 : b = 1 := by simp at hc; omega
    subst ha0 hb1; simp at hab_v; omega
  · rw [wordAvoids_201_iff]
    intro a b c hab hbc hc ⟨hbc_v, hca⟩
    have ha0 : a = 0 := by simp at hc; omega
    have hb1 : b = 1 := by simp at hc; omega
    have hc2 : c = 2 := by simp at hc; omega
    subst ha0 hb1 hc2; simp at hbc_v hca; omega
  · exact wordAvoids_of_length_lt (by simp)

private lemma treeChildren_pop_gtA (m : ℕ) :
    treeChildren patPop (gtA m) = gtA (m + 1) :: (List.Ico 1 (m + 1)).map (gtB m) := by
  rw [treeChildren_def, length_gtA, List.filter_eq_self.mpr fun e' he' ↦ by
    simp only [List.mem_map, List.mem_range] at he'; rcases he' with ⟨j, _, rfl⟩
    exact decide_eq_true (if hj : j = 0 then by
      simpa [hj, gtA_def, List.replicate_succ'] using gtA_avoids_patPop (m + 1)
    else gtB_avoids_patPop m j)]
  rw [← List.Ico.zero_bot, List.Ico.eq_cons (by omega : 0 < m + 1), List.map_cons]
  congr 1; simp [gtA_def, List.replicate_succ']

private lemma treeChildren_pop_gtB (m j : ℕ) :
    treeChildren patPop (gtB m j) = (List.range (m + 2)).map (fun k ↦ gtB m j ++ [k]) := by
  rw [treeChildren_def, length_gtB, List.filter_eq_self]; intro e' he'
  simp only [List.mem_map, List.mem_range] at he'
  rcases he' with ⟨k, _, rfl⟩; exact decide_eq_true (gtB_append_avoids_patPop m j k)

private lemma treeChildren_pop_gtC (m j : ℕ) :
    treeChildren patPop (gtC m j) = (List.range (m + 3)).map (fun k ↦ gtC m j ++ [k]) := by
  rw [treeChildren_def, length_gtC, List.filter_eq_self]; intro e' he'
  simp only [List.mem_map, List.mem_range] at he'
  rcases he' with ⟨k, _, rfl⟩; exact decide_eq_true (gtC_append_avoids_patPop m j k)

private lemma mem_le_or_ge_of_avoids_201_two (m j k : ℕ) {u : List ℕ}
    (h201 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [2, 0, 1]) :
    ∀ z ∈ u, z ≤ k ∨ j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hnot
  apply wordAvoids_201_iff.mp h201 m (m + 1) (m + 2 + r) (by omega) (by omega) (by simp; omega)
  have h1 : (List.replicate m 0 ++ j :: k :: u)[m]'(by simp) = j := by
    rw [List.getElem_append_right (by simp)]; simp
  have h2 : (List.replicate m 0 ++ j :: k :: u)[m + 1]'(by simp) = k := by
    rw [List.getElem_append_right (by simp)]; simp
  have h3 : (List.replicate m 0 ++ j :: k :: u)[m + 2 + r]'(by simp; omega) = u[r] := by
    rw [List.getElem_append_right (by simp; omega)]
    simp [show m + 2 + r - m = r + 2 by omega]
  rw [h1, h2, h3]; omega

private lemma mem_ge_of_avoids_120_two (m j k : ℕ) (hjk : j < k) {u : List ℕ}
    (h120 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [1, 2, 0]) :
    ∀ z ∈ u, j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hlt
  apply wordAvoids_120_iff.mp h120 m (m + 1) (m + 2 + r) (by omega) (by omega) (by simp; omega)
  have h1 : (List.replicate m 0 ++ j :: k :: u)[m]'(by simp) = j := by
    rw [List.getElem_append_right (by simp)]; simp
  have h2 : (List.replicate m 0 ++ j :: k :: u)[m + 1]'(by simp) = k := by
    rw [List.getElem_append_right (by simp)]; simp
  have h3 : (List.replicate m 0 ++ j :: k :: u)[m + 2 + r]'(by simp; omega) = u[r] := by
    rw [List.getElem_append_right (by simp; omega)]
    simp [show m + 2 + r - m = r + 2 by omega]
  rw [h1, h2, h3]; exact ⟨by omega, hjk⟩

private lemma wordAvoids_map_cons_cons_iff {P : ℕ → Prop} {τ : ℕ → ℕ} {j k : ℕ} {u p : List ℕ}
    (hmono : ∀ ⦃x y : ℕ⦄, P x → P y → x < y → τ x < τ y)
    (hj : P j) (hk : P k) (hu : ∀ z ∈ u, P z) :
    WordAvoids ((j :: k :: u).map τ) p ↔ WordAvoids (j :: k :: u) p := by
  have hmem : ∀ a ∈ j :: k :: u, P a := fun a ha ↦ by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hj
    · rcases List.mem_cons.mp ha' with rfl | ha''
      · exact hk
      · exact hu a ha''
  exact wordAvoids_map_iff_of_strictMonoOn
    (fun a ha b hb hab ↦ hmono (hmem a ha) (hmem b hb) hab) p

/-- Subtree isomorphism `𝐓(b_{m, j} k) ≅ 𝐓(c_{m + 1 - j + k, k + 1})` in `𝐈(120, 201, 1010)`
for `0 ≤ k < j ≤ m`. -/
theorem subtreeIso_pop_gtB_append_lt {m j k : ℕ} (hjm : j ≤ m) (hk : k < j) :
    SubtreeIso patPop (gtB m j ++ [k]) (gtC (m + 1 - j + k) (k + 1)) := by
  have he1 : gtB m j ++ [k] ∈ invSeqClass (patPop : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_patPop m j k⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass_patPop hjm).1, by simp; omega⟩
  let τ : ℕ → ℕ := fun x ↦ if x ≤ k then x else x + k + 1 - j
  let σ : ℕ → ℕ := fun y ↦ if y ≤ k then y else y + j - k - 1
  have hτ_mono : ∀ ⦃x y : ℕ⦄, (x ≤ k ∨ j ≤ x) → (y ≤ k ∨ j ≤ y) → x < y → τ x < τ y :=
    fun _ _ hx hy hxy ↦ by dsimp [τ]; rcases hx with _ | _ <;> rcases hy with _ | _ <;>
      split_ifs <;> omega
  have hdom : ∀ u, (∀ p ∈ patPop, WordAvoids (gtB m j ++ [k] ++ u) p) →
      ∀ z ∈ u, z ≤ k ∨ j ≤ z := fun u hu ↦
    mem_le_or_ge_of_avoids_201_two m j k
      (by simpa [gtB_def, List.append_assoc] using hu [2, 0, 1] (by simp))
  have hτj : τ j = k + 1 := by dsimp [τ]; split_ifs <;> omega
  have hτk : τ k = k := by dsimp [τ]; simp
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, z ≤ k ∨ j ≤ z) : ∀ p ∈ patPop,
      WordAvoids ((j :: k :: u).map τ) p ↔ WordAvoids (j :: k :: u) p := fun _ _ ↦
    wordAvoids_map_cons_cons_iff hτ_mono (Or.inr le_rfl) (Or.inl le_rfl) hu
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦
    hτ_mono (hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
      (hdom (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)) hxy) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtB, length_gtC, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], z ≤ k ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hjku : ∀ p ∈ patPop, WordAvoids (j :: k :: (s ++ [x])) p :=
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mp
        (by simpa [gtB_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; split_ifs <;> omega, ?_⟩
    have hmapped : ∀ p ∈ patPop, WordAvoids ((k + 1) :: k :: (s ++ [x]).map τ) p := fun p hp ↦ by
      simpa [hτj, hτk] using (hmap_iff (s ++ [x]) hu p hp).mpr (hjku p hp)
    simpa [gtC_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 1 - j + k)).mpr hmapped
  · intro s hs y hy hay
    simp only [List.length_append, length_gtB, length_gtC, List.length_singleton] at hy ⊢
    have hσ_mem : σ y ≤ k ∨ j ≤ σ y := by dsimp [σ]; split_ifs <;> [exact Or.inl ‹_›; omega]
    have hτσ : τ (σ y) = y := by dsimp [τ, σ]; split_ifs <;> omega
    have hu : ∀ z ∈ s ++ [σ y], z ≤ k ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ hσ_mem)
    have hmapped : ∀ p ∈ patPop, WordAvoids ((k + 1) :: k :: (s ++ [σ y]).map τ) p := by
      simpa [List.append_assoc, hτσ] using
        (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 1 - j + k)).mp
          (by simpa [gtC_def, List.append_assoc] using hay)
    have hjku : ∀ p ∈ patPop, WordAvoids (j :: k :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp (by simpa [hτj, hτk] using hmapped p hp)
    refine ⟨by dsimp [σ]; split_ifs <;> omega, hτσ, ?_⟩
    simpa [gtB_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mpr hjku

private lemma subtreeIso_of_sameLength_iff {P : Finset (List ℕ)} {e₁ e₂ : List ℕ}
    (he₁ : e₁ ∈ invSeqClass (P : Set (List ℕ))) (hlen : e₁.length = e₂.length)
    (hiff : ∀ u, (∀ p ∈ P, WordAvoids (e₁ ++ u) p) ↔ (∀ p ∈ P, WordAvoids (e₂ ++ u) p)) :
    SubtreeIso P e₁ e₂ := by
  refine SubtreeIso.of_letterMap he₁ id id (fun _ _ _ _ _ _ _ _ h ↦ h) ?_ ?_
  · intro s _ x hx hax
    refine ⟨by simpa [hlen] using hx, ?_⟩
    simpa [List.map_id, List.append_assoc] using
      (hiff (s ++ [x])).mp (by simpa [List.append_assoc] using hax)
  · intro s _ y hy hay
    refine ⟨by simpa [hlen] using hy, rfl, ?_⟩
    simpa [List.append_assoc] using
      (hiff (s ++ [y])).mpr (by simpa [List.map_id, List.append_assoc] using hay)

/-- Subtree isomorphism `𝐓(b_{m, j} j) ≅ 𝐓(b_{m + 1, j})` in `𝐈(120, 201, 1010)` for `j ≤ m`. -/
theorem subtreeIso_pop_gtB_append_eq {m j : ℕ} (hjm : j ≤ m) :
    SubtreeIso patPop (gtB m j ++ [j]) (gtB (m + 1) j) := by
  have he1 : gtB m j ++ [j] ∈ invSeqClass (patPop : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_patPop m j j⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass_patPop hjm).1, by simp; omega⟩
  have hiff : ∀ u, (∀ p ∈ patPop, WordAvoids (gtB m j ++ [j] ++ u) p) ↔
      (∀ p ∈ patPop, WordAvoids (gtB (m + 1) j ++ u) p) := fun u ↦ by
    have h1 := avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := j :: j :: u)
    have h2 := avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 1) (u := j :: u)
    have hdup : (∀ p ∈ patPop, WordAvoids (j :: j :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids (j :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) (patPop_subset_patPopD2 hp)).mp (h p hp),
       fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
    simpa [gtB_def, List.append_assoc] using h1.trans (hdup.trans h2.symm)
  exact subtreeIso_of_sameLength_iff he1 (by simp) hiff

/-- Subtree isomorphism `𝐓(b_{m, j} k) ≅ 𝐓(b_{m + 1 - j, k - j})` in `𝐈(120, 201, 1010)`
for `j < k ≤ m + 1`. -/
theorem subtreeIso_pop_gtB_append_gt {m j k : ℕ} (hjm : j ≤ m) (hjk : j < k) (hkm : k ≤ m + 1) :
    SubtreeIso patPop (gtB m j ++ [k]) (gtB (m + 1 - j) (k - j)) := by
  have he1 : gtB m j ++ [k] ∈ invSeqClass (patPop : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_patPop m j k⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass_patPop hjm).1, by simpa using hkm⟩
  let τ : ℕ → ℕ := (· - j)
  let σ : ℕ → ℕ := (· + j)
  have hge : ∀ u, (∀ p ∈ patPop, WordAvoids (gtB m j ++ [k] ++ u) p) → ∀ z ∈ u, j ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_120_two m j k hjk
      (by simpa [gtB_def, List.append_assoc] using hu [1, 2, 0] (by simp))
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) : ∀ p ∈ patPop,
      WordAvoids ((k :: u).map τ) p ↔ WordAvoids (k :: u) p := fun p _ ↦
    wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
      have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hjk.le) (hu a)
      have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hjk.le) (hu b)
      simp only [τ]; omega) p
  have hstrip_j (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) :
      (∀ p ∈ patPop, WordAvoids (j :: k :: u) p) ↔ (∀ p ∈ patPop, WordAvoids (k :: u) p) :=
    ⟨fun h p hp ↦ (h p hp).sublist (List.sublist_cons_self j _),
     fun h p hp ↦ (wordAvoids_cons_min_patPopD2
       (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hjk.le) (hu z))
       (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtB, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hku := (hstrip_j (s ++ [x]) hu).mp
      ((avoids_replicate_zero_iff patPop_subset_patPopD2 m).mp
        (by simpa [gtB_def, List.append_assoc] using hax))
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtB_def, List.append_assoc, τ] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 1 - j)).mpr
        fun p hp ↦ (hmap_iff (s ++ [x]) hu p hp).mpr (hku p hp)
  · intro s hs y hy hay
    simp only [List.length_append, length_gtB, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hku : ∀ p ∈ patPop, WordAvoids (k :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp <|
        ((avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 1 - j)).mp
          (by simpa [gtB_def, List.append_assoc] using hay) p hp |> fun h ↦ by
            simpa [τ, σ, Nat.add_sub_cancel] using h)
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtB_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mpr ((hstrip_j _ hu).mpr hku)

private lemma mem_le_or_ge_of_avoids_gtC_lt (m j k : ℕ) {u : List ℕ}
    (h201 : WordAvoids (List.replicate m 0 ++ j :: (j - 1) :: k :: u) [2, 0, 1]) :
    ∀ z ∈ u, z ≤ k ∨ j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hnot
  apply wordAvoids_201_iff.mp h201 m (m + 2) (m + 3 + r) (by omega) (by omega) (by simp; omega)
  have h1 : (List.replicate m 0 ++ j :: (j - 1) :: k :: u)[m]'(by simp) = j := by
    rw [List.getElem_append_right (by simp)]; simp
  have h2 : (List.replicate m 0 ++ j :: (j - 1) :: k :: u)[m + 2]'(by simp) = k := by
    rw [List.getElem_append_right (by simp)]; simp [show m + 2 - m = 2 by omega]
  have h3 : (List.replicate m 0 ++ j :: (j - 1) :: k :: u)[m + 3 + r]'(by simp; omega) = u[r] := by
    rw [List.getElem_append_right (by simp; omega)]
    simp [show m + 3 + r - m = r + 3 by omega]
  rw [h1, h2, h3]; omega

private lemma avoids_patPop_gtC_lt_iff {j k : ℕ} (hk : k < j) {u : List ℕ}
    (hu : ∀ z ∈ u, z ≤ k ∨ j ≤ z) :
    (∀ p ∈ patPop, WordAvoids (j :: (j - 1) :: k :: u) p) ↔
      (∀ p ∈ patPop, WordAvoids (j :: k :: u) p) := by
  rcases eq_or_lt_of_le (by omega : k ≤ j - 1) with rfl | hlt_kj1
  · exact ⟨fun h p hp ↦
        (wordAvoids_dup_patPopD2 (v₁ := [j]) (patPop_subset_patPopD2 hp)).mp (h p hp),
      fun h p hp ↦
        (wordAvoids_dup_patPopD2 (v₁ := [j]) (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
  · refine ⟨fun h p hp ↦ (h p hp).sublist (List.Sublist.cons_cons j (List.sublist_cons_self _ _)),
      fun h p hp ↦ ?_⟩
    set w := j :: (j - 1) :: k :: u with hw_def
    rintro ⟨f, hf, hord⟩
    have hw_not_j1 : ∀ t (ht : t < w.length), t ≠ 1 → w[t] ≤ k ∨ j ≤ w[t] := by
      intro t ht hne
      rcases t with _ | ⟨_ | ⟨_ | r⟩⟩
      · exact Or.inr le_rfl
      · exact absurd rfl hne
      · exact Or.inl le_rfl
      · exact hu _ (List.getElem_mem (by simp [w] at ht; omega))
    by_cases hall_ne1 : ∀ i : Fin p.length, (f i).1 ≠ 1
    · apply h p hp
      refine ⟨fun i ↦ ⟨if (f i).1 = 0 then 0 else (f i).1 - 1, idxSkip1_lt_len (f i).isLt⟩,
        fun a b hab ↦ ?_, fun a b ↦ ?_⟩
      · have := Fin.lt_def.mp (hf hab); have := hall_ne1 b
        simp only [Fin.lt_def]; split_ifs <;> omega
      · rw [getElem_idxSkip1_eq (hall_ne1 a) (f a).isLt,
          getElem_idxSkip1_eq (hall_ne1 b) (f b).isLt]
        exact hord a b
    · push Not at hall_ne1
      rcases hall_ne1 with ⟨i₀, hi₀⟩
      rcases mem_patPop_iff.mp hp with rfl | rfl | rfl
      · have hi₀_lt : i₀.1 < 3 := i₀.isLt
        have h01 := Fin.lt_def.mp (hf (by decide : (0 : Fin 3) < 1))
        have h12 := Fin.lt_def.mp (hf (by decide : (1 : Fin 3) < 2))
        have h20 := (hord 2 0).mpr (by decide)
        have h01_v := (hord 0 1).mpr (by decide)
        rcases (by omega : i₀.1 = 0 ∨ i₀.1 = 1 ∨ i₀.1 = 2) with h0 | h1 | h2
        · have hi_eq : i₀ = 0 := Fin.ext h0; subst hi_eq
          have hw0 : w[(f 0).1] = j - 1 := by simp [w, hi₀]
          have hb1 := hw_not_j1 (f 1).1 (f 1).isLt (by omega)
          have hb2 := hw_not_j1 (f 2).1 (f 2).isLt (by omega)
          have hf1_ge_j : j ≤ w[(f 1).1] := by rcases hb1 with _ | hge <;> [omega; exact hge]
          have hf2_le_k : w[(f 2).1] ≤ k := by rcases hb2 with hle | _ <;> [exact hle; omega]
          have hf1_ge3 : 3 ≤ (f 1).1 := by
            by_contra hlt3
            have h2_eq : (f 1).1 = 2 := by omega
            have : w[(f 1).1] = k := by simp [w, h2_eq]
            omega
          let i1' := (f 1).1 - 1
          let i2' := (f 2).1 - 1
          have hi1_lt : i1' < (j :: k :: u).length := by
            have hlt_f := (f 1).isLt; simp [w] at hlt_f; simp [i1']; omega
          have hi2_lt : i2' < (j :: k :: u).length := by
            have hlt_f := (f 2).isLt; simp [w] at hlt_f; simp [i2']; omega
          have hv1 : (j :: k :: u)[i1'] = w[(f 1).1] := by
            simpa [i1', show (f 1).1 ≠ 0 by omega] using
              getElem_idxSkip1_eq (by omega : (f 1).1 ≠ 1) (f 1).isLt
          have hv2 : (j :: k :: u)[i2'] = w[(f 2).1] := by
            simpa [i2', show (f 2).1 ≠ 0 by omega] using
              getElem_idxSkip1_eq (by omega : (f 2).1 ≠ 1) (f 2).isLt
          rcases lt_or_eq_of_le hf1_ge_j with hgt_j | heq_j
          · apply wordAvoids_120_iff.mp (h [1, 2, 0] (by simp)) 0 i1' i2'
              (by simp [i1']; omega) (by simp [i1', i2']; omega) hi2_lt
            rw [show (j :: k :: u)[0] = j from rfl, hv1, hv2]; exact ⟨by omega, hgt_j⟩
          · rcases lt_or_eq_of_le hf2_le_k with hlt_k | heq_k
            · apply wordAvoids_120_iff.mp (h [1, 2, 0] (by simp)) 1 i1' i2'
                (by simp [i1']; omega) (by simp [i1', i2']; omega) hi2_lt
              rw [show (j :: k :: u)[1] = k from rfl, hv1, hv2]; exact ⟨hlt_k, by omega⟩
            · apply h [1, 0, 1, 0] (by simp)
              exact wordContains_1010_iff.mpr ⟨0, 1, i1', i2', by decide,
                by simp [i1']; omega, by simp [i1', i2']; omega, hi2_lt, hk,
                by rw [hv1]; exact heq_j, by rw [hv2]; exact heq_k.symm⟩
        · have hi_eq : i₀ = 1 := Fin.ext h1; subst hi_eq
          have hf0 : (f 0).1 = 0 := by omega
          have hw0 : w[(f 0).1] = j := by simp [w, hf0]
          have hw1 : w[(f 1).1] = j - 1 := by simp [w, hi₀]
          omega
        · have hi_eq : i₀ = 2 := Fin.ext h2; subst hi_eq; omega
      · have hi₀_lt : i₀.1 < 3 := i₀.isLt
        have h01 := Fin.lt_def.mp (hf (by decide : (0 : Fin 3) < 1))
        have h12 := Fin.lt_def.mp (hf (by decide : (1 : Fin 3) < 2))
        have h12_v := (hord 1 2).mpr (by decide)
        have h20_v := (hord 2 0).mpr (by decide)
        rcases (by omega : i₀.1 = 0 ∨ i₀.1 = 1 ∨ i₀.1 = 2) with h0 | h1 | h2
        · have hi_eq : i₀ = 0 := Fin.ext h0; subst hi_eq
          have hw0 : w[(f 0).1] = j - 1 := by simp [w, hi₀]
          let i1' := (f 1).1 - 1
          let i2' := (f 2).1 - 1
          have hi2_lt : i2' < (j :: k :: u).length := by
            have hlt_f := (f 2).isLt; simp [w] at hlt_f; simp [i2']; omega
          have hv1 : (j :: k :: u)[i1']'(by simp [i1'] at hi2_lt ⊢; omega) = w[(f 1).1] := by
            simpa [i1', show (f 1).1 ≠ 0 by omega] using
              getElem_idxSkip1_eq (by omega : (f 1).1 ≠ 1) (f 1).isLt
          have hv2 : (j :: k :: u)[i2'] = w[(f 2).1] := by
            simpa [i2', show (f 2).1 ≠ 0 by omega] using
              getElem_idxSkip1_eq (by omega : (f 2).1 ≠ 1) (f 2).isLt
          apply wordAvoids_201_iff.mp (h [2, 0, 1] (by simp)) 0 i1' i2'
            (by simp [i1']; omega) (by simp [i1', i2']; omega) hi2_lt
          rw [show (j :: k :: u)[0] = j from rfl, hv1, hv2]; exact ⟨h12_v, by omega⟩
        · have hi_eq : i₀ = 1 := Fin.ext h1; subst hi_eq
          have hf0 : (f 0).1 = 0 := by omega
          have hw0 : w[(f 0).1] = j := by simp [w, hf0]
          have hw1 : w[(f 1).1] = j - 1 := by simp [w, hi₀]
          omega
        · have hi_eq : i₀ = 2 := Fin.ext h2; subst hi_eq; omega
      · have hi₀_lt : i₀.1 < 4 := i₀.isLt
        have h02_eq : w[(f 0).1] = w[(f 2).1] := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := (hord 0 2).mp hlt; simp at this
          · have := (hord 2 0).mp hlt; simp at this
        have h13_eq : w[(f 1).1] = w[(f 3).1] := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · have := (hord 1 3).mp hlt; simp at this
          · have := (hord 3 1).mp hlt; simp at this
        have h02_ne : (f 0).1 ≠ (f 2).1 := (Fin.lt_def.mp (hf (by decide : (0 : Fin 4) < 2))).ne
        have h13_ne : (f 1).1 ≠ (f 3).1 := (Fin.lt_def.mp (hf (by decide : (1 : Fin 4) < 3))).ne
        have hval_i₀ : w[(f i₀).1] = j - 1 := by simp [w, hi₀]
        rcases (by omega : i₀.1 = 0 ∨ i₀.1 = 1 ∨ i₀.1 = 2 ∨ i₀.1 = 3) with h0 | h1 | h2 | h3
        · have hi_eq : i₀ = 0 := Fin.ext h0; subst hi_eq
          rcases hw_not_j1 (f 2).1 (f 2).isLt (by omega) with _ | _ <;> omega
        · have hi_eq : i₀ = 1 := Fin.ext h1; subst hi_eq
          rcases hw_not_j1 (f 3).1 (f 3).isLt (by omega) with _ | _ <;> omega
        · have hi_eq : i₀ = 2 := Fin.ext h2; subst hi_eq
          rcases hw_not_j1 (f 0).1 (f 0).isLt (by omega) with _ | _ <;> omega
        · have hi_eq : i₀ = 3 := Fin.ext h3; subst hi_eq
          rcases hw_not_j1 (f 1).1 (f 1).isLt (by omega) with _ | _ <;> omega

/-- Subtree isomorphism `𝐓(c_{m, j} k) ≅ 𝐓(c_{m + 2 - j + k, k + 1})` in `𝐈(120, 201, 1010)`
for `0 ≤ k < j ≤ m`. -/
theorem subtreeIso_pop_gtC_append_lt {m j k : ℕ} (hjm : j ≤ m) (hk : k < j) :
    SubtreeIso patPop (gtC m j ++ [k]) (gtC (m + 2 - j + k) (k + 1)) := by
  have he1 : gtC m j ++ [k] ∈ invSeqClass (patPop : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtC_append_avoids_patPop m j k⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtC_mem_invSeqClass_patPop hjm).1, by simp; omega⟩
  let τ : ℕ → ℕ := fun x ↦ if x ≤ k then x else x + k + 1 - j
  let σ : ℕ → ℕ := fun y ↦ if y ≤ k then y else y + j - k - 1
  have hτ_mono : ∀ ⦃x y : ℕ⦄, (x ≤ k ∨ j ≤ x) → (y ≤ k ∨ j ≤ y) → x < y → τ x < τ y :=
    fun _ _ hx hy hxy ↦ by dsimp [τ]; rcases hx with _ | _ <;> rcases hy with _ | _ <;>
      split_ifs <;> omega
  have hdom : ∀ u, (∀ p ∈ patPop, WordAvoids (gtC m j ++ [k] ++ u) p) →
      ∀ z ∈ u, z ≤ k ∨ j ≤ z := fun u hu ↦
    mem_le_or_ge_of_avoids_gtC_lt m j k
      (by simpa [gtC_def, List.append_assoc] using hu [2, 0, 1] (by simp))
  have hτj : τ j = k + 1 := by dsimp [τ]; split_ifs <;> omega
  have hτk : τ k = k := by dsimp [τ]; simp
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, z ≤ k ∨ j ≤ z) : ∀ p ∈ patPop,
      WordAvoids ((j :: k :: u).map τ) p ↔ WordAvoids (j :: k :: u) p := fun _ _ ↦
    wordAvoids_map_cons_cons_iff hτ_mono (Or.inr le_rfl) (Or.inl le_rfl) hu
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦
    hτ_mono (hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
      (hdom (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)) hxy) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtC, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], z ≤ k ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hjku : ∀ p ∈ patPop, WordAvoids (j :: k :: (s ++ [x])) p :=
      (avoids_patPop_gtC_lt_iff hk hu).mp <|
        (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mp
          (by simpa [gtC_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; split_ifs <;> omega, ?_⟩
    have hmapped : ∀ p ∈ patPop, WordAvoids ((k + 1) :: k :: (s ++ [x]).map τ) p := fun p hp ↦ by
      simpa [hτj, hτk] using (hmap_iff (s ++ [x]) hu p hp).mpr (hjku p hp)
    simpa [gtC_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 2 - j + k)).mpr hmapped
  · intro s hs y hy hay
    simp only [List.length_append, length_gtC, List.length_singleton] at hy ⊢
    have hσ_mem : σ y ≤ k ∨ j ≤ σ y := by dsimp [σ]; split_ifs <;> [exact Or.inl ‹_›; omega]
    have hτσ : τ (σ y) = y := by dsimp [τ, σ]; split_ifs <;> omega
    have hu : ∀ z ∈ s ++ [σ y], z ≤ k ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ hσ_mem)
    have hmapped : ∀ p ∈ patPop, WordAvoids ((k + 1) :: k :: (s ++ [σ y]).map τ) p := by
      simpa [List.append_assoc, hτσ] using
        (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 2 - j + k)).mp
          (by simpa [gtC_def, List.append_assoc] using hay)
    have hjku : ∀ p ∈ patPop, WordAvoids (j :: k :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp (by simpa [hτj, hτk] using hmapped p hp)
    refine ⟨by dsimp [σ]; split_ifs <;> omega, hτσ, ?_⟩
    simpa [gtC_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mpr
        ((avoids_patPop_gtC_lt_iff hk hu).mpr hjku)

private lemma mem_ge_of_avoids_gtC_eq (m j : ℕ) (hj : 1 ≤ j) {u : List ℕ}
    (h120 : WordAvoids (List.replicate m 0 ++ j :: (j - 1) :: j :: u) [1, 2, 0])
    (h1010 : WordAvoids (List.replicate m 0 ++ j :: (j - 1) :: j :: u) [1, 0, 1, 0]) :
    ∀ z ∈ u, j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hlt
  have hlen : m + 3 + r < (List.replicate m 0 ++ j :: (j - 1) :: j :: u).length := by simp; omega
  have h0 : (List.replicate m 0 ++ j :: (j - 1) :: j :: u)[m]'(by simp) = j := by
    rw [List.getElem_append_right (by simp)]; simp
  have h1 : (List.replicate m 0 ++ j :: (j - 1) :: j :: u)[m + 1]'(by simp) = j - 1 := by
    rw [List.getElem_append_right (by simp)]; simp
  have h2 : (List.replicate m 0 ++ j :: (j - 1) :: j :: u)[m + 2]'(by simp) = j := by
    rw [List.getElem_append_right (by simp)]; simp [show m + 2 - m = 2 by omega]
  have h3 : (List.replicate m 0 ++ j :: (j - 1) :: j :: u)[m + 3 + r] = u[r] := by
    rw [List.getElem_append_right (by simp; omega)]
    simp [show m + 3 + r - m = r + 3 by omega]
  rcases lt_or_eq_of_le (by omega : u[r] ≤ j - 1) with hlt_pred | heq_pred
  · apply wordAvoids_120_iff.mp h120 (m + 1) (m + 2) (m + 3 + r) (by omega) (by omega) hlen
    rw [h1, h2, h3]; exact ⟨hlt_pred, by omega⟩
  · apply h1010
    exact wordContains_1010_iff.mpr ⟨m, m + 1, m + 2, m + 3 + r, by omega, by omega, by omega,
      hlen, by rw [h0, h1]; omega, by rw [h0, h2], by rw [h1, h3]; exact heq_pred.symm⟩

private lemma mem_ge_of_avoids_gtC_gt (m j k : ℕ) (hjk : j < k) {u : List ℕ}
    (h120 : WordAvoids (List.replicate m 0 ++ j :: (j - 1) :: k :: u) [1, 2, 0]) :
    ∀ z ∈ u, j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hlt
  apply wordAvoids_120_iff.mp h120 m (m + 2) (m + 3 + r) (by omega) (by omega) (by simp; omega)
  have h0 : (List.replicate m 0 ++ j :: (j - 1) :: k :: u)[m]'(by simp) = j := by
    rw [List.getElem_append_right (by simp)]; simp
  have h2 : (List.replicate m 0 ++ j :: (j - 1) :: k :: u)[m + 2]'(by simp) = k := by
    rw [List.getElem_append_right (by simp)]; simp [show m + 2 - m = 2 by omega]
  have h3 : (List.replicate m 0 ++ j :: (j - 1) :: k :: u)[m + 3 + r]'(by simp; omega) = u[r] := by
    rw [List.getElem_append_right (by simp; omega)]
    simp [show m + 3 + r - m = r + 3 by omega]
  rw [h0, h2, h3]; exact ⟨by omega, hjk⟩

/-- Subtree isomorphism `𝐓(c_{m, j} j) ≅ 𝐓(a_{m + 3 - j})` in `𝐈(120, 201, 1010)` for
`1 ≤ j ≤ m`. -/
theorem subtreeIso_pop_gtC_append_eq {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    SubtreeIso patPop (gtC m j ++ [j]) (gtA (m + 3 - j)) := by
  have he1 : gtC m j ++ [j] ∈ invSeqClass (patPop : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtC_append_avoids_patPop m j j⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtC_mem_invSeqClass_patPop hjm).1, by simp; omega⟩
  let τ : ℕ → ℕ := (· - j)
  let σ : ℕ → ℕ := (· + j)
  have hge : ∀ u, (∀ p ∈ patPop, WordAvoids (gtC m j ++ [j] ++ u) p) → ∀ z ∈ u, j ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_gtC_eq m j hj
      (by simpa [gtC_def, List.append_assoc] using hu [1, 2, 0] (by simp))
      (by simpa [gtC_def, List.append_assoc] using hu [1, 0, 1, 0] (by simp))
  have hiff_u (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) :
      (∀ p ∈ patPop, WordAvoids (j :: (j - 1) :: j :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids (u.map τ) p) := by
    have h1 : (∀ p ∈ patPop, WordAvoids (j :: (j - 1) :: j :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids (j :: j :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_skip_unique_pred hj le_rfl hu
          (patPop_subset_patPopD2 hp)).mp (h p hp),
       fun h p hp ↦ (wordAvoids_skip_unique_pred hj le_rfl hu
          (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
    have h2 : (∀ p ∈ patPop, WordAvoids (j :: j :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids (j :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) (patPop_subset_patPopD2 hp)).mp (h p hp),
       fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
    have h3 : (∀ p ∈ patPop, WordAvoids (j :: u) p) ↔ (∀ p ∈ patPop, WordAvoids u p) :=
      ⟨fun h p hp ↦ (wordAvoids_cons_min_patPopD2 hu (patPop_subset_patPopD2 hp)).mp (h p hp),
       fun h p hp ↦ (wordAvoids_cons_min_patPopD2 hu (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
    have h4 : (∀ p ∈ patPop, WordAvoids u p) ↔ (∀ p ∈ patPop, WordAvoids (u.map τ) p) :=
      ⟨fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := hu a ha; have := hu b hb; simp only [τ]; omega) p).mpr (h p hp),
       fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := hu a ha; have := hu b hb; simp only [τ]; omega) p).mp (h p hp)⟩
    exact h1.trans (h2.trans (h3.trans h4))
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtC, length_gtA, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hmap := (hiff_u (s ++ [x]) hu).mp <|
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mp
        (by simpa [gtC_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtA_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 3 - j)).mpr hmap
  · intro s hs y hy hay
    simp only [List.length_append, length_gtC, length_gtA, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hmap : ∀ p ∈ patPop, WordAvoids ((s ++ [σ y]).map τ) p := by
      simpa [List.append_assoc, τ, σ, Nat.add_sub_cancel] using
        (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 3 - j)).mp
          (by simpa [gtA_def, List.append_assoc] using hay)
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtC_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mpr ((hiff_u _ hu).mpr hmap)

/-- Subtree isomorphism `𝐓(c_{m, j} k) ≅ 𝐓(b_{m + 2 - j, k - j})` in `𝐈(120, 201, 1010)`
for `1 ≤ j ≤ m` and `j < k ≤ m + 2`. -/
theorem subtreeIso_pop_gtC_append_gt {m j k : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hjk : j < k)
    (hkm : k ≤ m + 2) :
    SubtreeIso patPop (gtC m j ++ [k]) (gtB (m + 2 - j) (k - j)) := by
  have he1 : gtC m j ++ [k] ∈ invSeqClass (patPop : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtC_append_avoids_patPop m j k⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtC_mem_invSeqClass_patPop hjm).1, by simpa using hkm⟩
  let τ : ℕ → ℕ := (· - j)
  let σ : ℕ → ℕ := (· + j)
  have hge : ∀ u, (∀ p ∈ patPop, WordAvoids (gtC m j ++ [k] ++ u) p) → ∀ z ∈ u, j ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_gtC_gt m j k hjk
      (by simpa [gtC_def, List.append_assoc] using hu [1, 2, 0] (by simp))
  have hiff_u (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) :
      (∀ p ∈ patPop, WordAvoids (j :: (j - 1) :: k :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids ((k :: u).map τ) p) := by
    have h1 : (∀ p ∈ patPop, WordAvoids (j :: (j - 1) :: k :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids (j :: k :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_skip_unique_pred hj hjk.le hu
          (patPop_subset_patPopD2 hp)).mp (h p hp),
       fun h p hp ↦ (wordAvoids_skip_unique_pred hj hjk.le hu
          (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
    have h2 : (∀ p ∈ patPop, WordAvoids (j :: k :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids (k :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_cons_min_patPopD2
          (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hjk.le) (hu z))
          (patPop_subset_patPopD2 hp)).mp (h p hp),
       fun h p hp ↦ (wordAvoids_cons_min_patPopD2
          (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hjk.le) (hu z))
          (patPop_subset_patPopD2 hp)).mpr (h p hp)⟩
    have h3 : (∀ p ∈ patPop, WordAvoids (k :: u) p) ↔
        (∀ p ∈ patPop, WordAvoids ((k :: u).map τ) p) :=
      ⟨fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hjk.le) (hu a)
          have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hjk.le) (hu b)
          simp only [τ]; omega) p).mpr (h p hp),
       fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hjk.le) (hu a)
          have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hjk.le) (hu b)
          simp only [τ]; omega) p).mp (h p hp)⟩
    exact h1.trans (h2.trans h3)
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtC, length_gtB, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hmap := (hiff_u (s ++ [x]) hu).mp <|
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mp
        (by simpa [gtC_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtB_def, List.append_assoc, τ] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 2 - j)).mpr hmap
  · intro s hs y hy hay
    simp only [List.length_append, length_gtC, length_gtB, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hmap : ∀ p ∈ patPop, WordAvoids ((k :: (s ++ [σ y])).map τ) p := by
      simpa [List.append_assoc, τ, σ, Nat.add_sub_cancel] using
        (avoids_replicate_zero_iff patPop_subset_patPopD2 (m + 2 - j)).mp
          (by simpa [gtB_def, List.append_assoc] using hay)
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtC_def, List.append_assoc] using
      (avoids_replicate_zero_iff patPop_subset_patPopD2 m).mpr ((hiff_u _ hu).mpr hmap)

private lemma forall₂_append_rel {α β : Type*} {R : α → β → Prop} {l₁ r₁ : List α}
    {l₂ r₂ : List β} (hl : List.Forall₂ R l₁ l₂) (hr : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction hl with | nil => exact hr | cons a _ ih => exact .cons a ih

/-- First succession rule for `𝐈(120, 201, 1010)`:
`a_m ⇝ a_{m+1}, b_{m, 1}, ..., b_{m, m}`. -/
theorem succession_rule_pop_gtA (m : ℕ) :
    SuccessionRule patPop (gtA m) (gtA (m + 1) :: (List.Ico 1 (m + 1)).map (gtB m)) := by
  rw [successionRule_iff, treeChildren_pop_gtA]
  exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ SubtreeIso.refl patPop _⟩

/-- Second succession rule for `𝐈(120, 201, 1010)`:
`b_{m, j} ⇝ c_{m+1-j, 1}, ..., c_{m, j}, b_{m+1, j}, b_{m+1-j, 1}, ..., b_{m+1-j, m+1-j}`
for `j ≤ m`. -/
theorem succession_rule_pop_gtB {m j : ℕ} (hjm : j ≤ m) :
    SuccessionRule patPop (gtB m j)
      ((List.range j).map (fun k ↦ gtC (m + 1 - j + k) (k + 1)) ++ [gtB (m + 1) j] ++
        (List.Ico 1 (m + 2 - j)).map (gtB (m + 1 - j))) := by
  rw [successionRule_iff, treeChildren_pop_gtB]
  have hsplit : List.range (m + 2) = List.range j ++ [j] ++ List.Ico (j + 1) (m + 2) := by
    rw [← List.Ico.zero_bot, ← List.Ico.zero_bot, List.append_assoc, List.singleton_append,
      ← List.Ico.eq_cons (by omega : j < m + 2),
      List.Ico.append_consecutive (by omega) (by omega)]
  rw [hsplit, List.map_append, List.map_append, List.map_singleton]
  refine forall₂_append_rel
    (forall₂_append_rel ?_ (.cons (subtreeIso_pop_gtB_append_eq hjm) .nil)) ?_
  · rw [List.forall₂_iff_get]; refine ⟨by simp, fun i hi₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact subtreeIso_pop_gtB_append_lt hjm (by simpa using hi₁)
  · have hico : List.Ico (j + 1) (m + 2) = (List.Ico 1 (m + 2 - j)).map (j + ·) := by
      rw [List.Ico.map_add, show 1 + j = j + 1 by omega, show m + 2 - j + j = m + 2 by omega]
    rw [hico, List.map_map, List.forall₂_iff_get]; refine ⟨by simp, fun i _ hi₂ ↦ ?_⟩
    have hi' : i < (List.Ico 1 (m + 2 - j)).length := by simpa using hi₂
    have hmem := List.Ico.mem.mp (List.getElem_mem hi')
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
    simpa [Nat.add_sub_cancel_left] using
      subtreeIso_pop_gtB_append_gt hjm (k := j + (List.Ico 1 (m + 2 - j))[i]'hi')
        (by omega) (by omega)

/-- Third succession rule for `𝐈(120, 201, 1010)`:
`c_{m, j} ⇝ c_{m+2-j, 1}, ..., c_{m+1, j}, a_{m+3-j}, b_{m+2-j, 1}, ..., b_{m+2-j, m+2-j}`
for `1 ≤ j ≤ m`. -/
theorem succession_rule_pop_gtC {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    SuccessionRule patPop (gtC m j)
      ((List.range j).map (fun k ↦ gtC (m + 2 - j + k) (k + 1)) ++ [gtA (m + 3 - j)] ++
        (List.Ico 1 (m + 3 - j)).map (gtB (m + 2 - j))) := by
  rw [successionRule_iff, treeChildren_pop_gtC]
  have hsplit : List.range (m + 3) = List.range j ++ [j] ++ List.Ico (j + 1) (m + 3) := by
    rw [← List.Ico.zero_bot, ← List.Ico.zero_bot, List.append_assoc, List.singleton_append,
      ← List.Ico.eq_cons (by omega : j < m + 3),
      List.Ico.append_consecutive (by omega) (by omega)]
  rw [hsplit, List.map_append, List.map_append, List.map_singleton]
  refine forall₂_append_rel
    (forall₂_append_rel ?_ (.cons (subtreeIso_pop_gtC_append_eq hj hjm) .nil)) ?_
  · rw [List.forall₂_iff_get]; refine ⟨by simp, fun i hi₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact subtreeIso_pop_gtC_append_lt hjm (by simpa using hi₁)
  · have hico : List.Ico (j + 1) (m + 3) = (List.Ico 1 (m + 3 - j)).map (j + ·) := by
      rw [List.Ico.map_add, show 1 + j = j + 1 by omega, show m + 3 - j + j = m + 3 by omega]
    rw [hico, List.map_map, List.forall₂_iff_get]; refine ⟨by simp, fun i _ hi₂ ↦ ?_⟩
    have hi' : i < (List.Ico 1 (m + 3 - j)).length := by simpa using hi₂
    have hmem := List.Ico.mem.mp (List.getElem_mem hi')
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
    simpa [Nat.add_sub_cancel_left] using
      subtreeIso_pop_gtC_append_gt hj hjm (k := j + (List.Ico 1 (m + 3 - j))[i]'hi')
        (by omega) (by omega)

/-! ### 3. Subsection 4.3: Generating tree for depth-`2` pop stacks `𝐈(120, 201, 210, 1010)` -/

/-- Every label `a_m = 0^m` avoids `patPopD2`. -/
theorem gtA_avoids_patPopD2 (m : ℕ) : ∀ p ∈ patPopD2, WordAvoids (gtA m) p := fun p hp ↦ by
  rw [gtA_def, ← List.append_nil (List.replicate m 0)]
  exact (avoids_replicate_zero_iff (Finset.Subset.refl _) m (u := [])).mpr
    (avoids_patPop_of_length_le_two (by simp)) p hp

/-- Every label `b_{m, j} = 0^m j` avoids `patPopD2`. -/
theorem gtB_avoids_patPopD2 (m j : ℕ) : ∀ p ∈ patPopD2, WordAvoids (gtB m j) p :=
  (avoids_replicate_zero_iff (Finset.Subset.refl _) m (u := [j])).mpr
    (avoids_patPop_of_length_le_two (by simp))

/-- Every label `c_m = 0^m 1 0` avoids `patPopD2`. -/
theorem gtCD2_avoids_patPopD2 (m : ℕ) : ∀ p ∈ patPopD2, WordAvoids (gtCD2 m) p :=
  (avoids_replicate_zero_iff (Finset.Subset.refl _) m (u := [1, 0])).mpr
    (avoids_patPop_of_length_le_two (by simp))

/-- Every label `a_m = 0^m` belongs to `𝐈(120, 201, 210, 1010)`. -/
theorem gtA_mem_invSeqClass_patPopD2 (m : ℕ) : gtA m ∈ invSeqClass (patPopD2 : Set (List ℕ)) :=
  mem_invSeqClass.mpr ⟨isInversionSeq_replicate_zero m, gtA_avoids_patPopD2 m⟩

/-- Every label `b_{m, j} = 0^m j` with `j ≤ m` belongs to `𝐈(120, 201, 210, 1010)`. -/
theorem gtB_mem_invSeqClass_patPopD2 {m j : ℕ} (hjm : j ≤ m) :
    gtB m j ∈ invSeqClass (patPopD2 : Set (List ℕ)) :=
  mem_invSeqClass.mpr ⟨(gtB_mem_invSeqClass_patPop hjm).1, gtB_avoids_patPopD2 m j⟩

/-- Every label `c_m = 0^m 1 0` with `1 ≤ m` belongs to `𝐈(120, 201, 210, 1010)`. -/
theorem gtCD2_mem_invSeqClass_patPopD2 {m : ℕ} (hm : 1 ≤ m) :
    gtCD2 m ∈ invSeqClass (patPopD2 : Set (List ℕ)) :=
  mem_invSeqClass.mpr ⟨(gtC_mem_invSeqClass_patPop hm).1, gtCD2_avoids_patPopD2 m⟩

private lemma gtB_append_avoids_patPopD2 (m j k : ℕ) :
    ∀ p ∈ patPopD2, WordAvoids (gtB m j ++ [k]) p := by
  rw [gtB_def, List.append_assoc]
  exact (avoids_replicate_zero_iff (Finset.Subset.refl _) m (u := [j, k])).mpr
    (avoids_patPop_of_length_le_two (by simp))

private lemma gtCD2_append_avoids_patPopD2 (m k : ℕ) :
    ∀ p ∈ patPopD2, WordAvoids (gtCD2 m ++ [k]) p := by
  intro p hp
  rcases mem_patPopD2_iff.mp hp with rfl | rfl | rfl | rfl
  · exact gtC_append_avoids_patPop m 1 k [1, 2, 0] (by simp)
  · exact gtC_append_avoids_patPop m 1 k [2, 0, 1] (by simp)
  · rw [gtCD2_def, List.append_assoc]
    refine (avoids_replicate_zero_iff (Finset.Subset.refl _) m
      (u := [1, 0, k])).mpr (fun q hq ↦ ?_) [2, 1, 0] (by simp)
    rcases mem_patPopD2_iff.mp hq with rfl | rfl | rfl | rfl
    · exact (avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := [1, 0, k])).mp
        (by simpa [gtC_def, List.append_assoc] using gtC_append_avoids_patPop m 1 k)
        [1, 2, 0] (by simp)
    · exact (avoids_replicate_zero_iff patPop_subset_patPopD2 m (u := [1, 0, k])).mp
        (by simpa [gtC_def, List.append_assoc] using gtC_append_avoids_patPop m 1 k)
        [2, 0, 1] (by simp)
    · rw [wordAvoids_210_iff]
      intro a b c hab hbc hc ⟨hcb, hba⟩
      have ha0 : a = 0 := by simp at hc; omega
      have hb1 : b = 1 := by simp at hc; omega
      subst ha0 hb1; simp at hcb
    · exact wordAvoids_of_length_lt (by simp)
  · exact gtC_append_avoids_patPop m 1 k [1, 0, 1, 0] (by simp)

private lemma treeChildren_popD2_gtA (m : ℕ) :
    treeChildren patPopD2 (gtA m) = gtA (m + 1) :: (List.Ico 1 (m + 1)).map (gtB m) := by
  rw [treeChildren_def, length_gtA, List.filter_eq_self.mpr fun e' he' ↦ by
    simp only [List.mem_map, List.mem_range] at he'; rcases he' with ⟨j, _, rfl⟩
    exact decide_eq_true (if hj : j = 0 then by
      simpa [hj, gtA_def, List.replicate_succ'] using gtA_avoids_patPopD2 (m + 1)
    else gtB_avoids_patPopD2 m j)]
  rw [← List.Ico.zero_bot, List.Ico.eq_cons (by omega : 0 < m + 1), List.map_cons]
  congr 1; simp [gtA_def, List.replicate_succ']

private lemma treeChildren_popD2_gtB (m j : ℕ) :
    treeChildren patPopD2 (gtB m j) = (List.range (m + 2)).map (fun k ↦ gtB m j ++ [k]) := by
  rw [treeChildren_def, length_gtB, List.filter_eq_self]; intro e' he'
  simp only [List.mem_map, List.mem_range] at he'
  rcases he' with ⟨k, _, rfl⟩; exact decide_eq_true (gtB_append_avoids_patPopD2 m j k)

private lemma treeChildren_popD2_gtCD2 (m : ℕ) :
    treeChildren patPopD2 (gtCD2 m) = (List.range (m + 3)).map (fun k ↦ gtCD2 m ++ [k]) := by
  rw [treeChildren_def, length_gtCD2, List.filter_eq_self]; intro e' he'
  simp only [List.mem_map, List.mem_range] at he'
  rcases he' with ⟨k, _, rfl⟩; exact decide_eq_true (gtCD2_append_avoids_patPopD2 m k)

private lemma mem_eq_or_ge_of_avoids_201_210_two (m j k : ℕ) (hk : k < j) {u : List ℕ}
    (h201 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [2, 0, 1])
    (h210 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [2, 1, 0]) :
    ∀ z ∈ u, z = k ∨ j ≤ z := by
  intro z hz
  have h1 := mem_le_or_ge_of_avoids_201_two m j k h201 z hz
  rcases h1 with hle | hge
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
      exfalso
      apply wordAvoids_210_iff.mp h210 m (m + 1) (m + 2 + r) (by omega) (by omega) (by simp; omega)
      have hv0 : (List.replicate m 0 ++ j :: k :: u)[m]'(by simp) = j := by
        rw [List.getElem_append_right (by simp)]; simp
      have hv1 : (List.replicate m 0 ++ j :: k :: u)[m + 1]'(by simp) = k := by
        rw [List.getElem_append_right (by simp)]; simp
      have hv2 : (List.replicate m 0 ++ j :: k :: u)[m + 2 + r]'(by simp; omega) = u[r] := by
        rw [List.getElem_append_right (by simp; omega)]
        simp [show m + 2 + r - m = r + 2 by omega]
      rw [hv0, hv1, hv2]; exact ⟨hlt, hk⟩
    · exact Or.inl rfl
  · exact Or.inr hge

/-- Subtree isomorphism `𝐓_P(b_{m, j} i) ≅ 𝐓_P(c_{m + 1 - j})` in `𝐈(120, 201, 210, 1010)`
for `0 ≤ i < j ≤ m`. -/
theorem subtreeIso_popD2_gtB_append_lt {m j i : ℕ} (hjm : j ≤ m) (hi : i < j) :
    SubtreeIso patPopD2 (gtB m j ++ [i]) (gtCD2 (m + 1 - j)) := by
  have he1 : gtB m j ++ [i] ∈ invSeqClass (patPopD2 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_patPopD2 m j i⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass_patPopD2 hjm).1, by simp; omega⟩
  let τ : ℕ → ℕ := fun x ↦ if x = i then 0 else x + 1 - j
  let σ : ℕ → ℕ := fun y ↦ if y = 0 then i else y + j - 1
  have hτ_mono : ∀ ⦃x y : ℕ⦄, (x = i ∨ j ≤ x) → (y = i ∨ j ≤ y) → x < y → τ x < τ y :=
    fun _ _ hx hy hxy ↦ by dsimp [τ]; rcases hx with rfl | _ <;> rcases hy with rfl | _ <;>
      split_ifs <;> omega
  have hdom : ∀ u, (∀ p ∈ patPopD2, WordAvoids (gtB m j ++ [i] ++ u) p) →
      ∀ z ∈ u, z = i ∨ j ≤ z := fun u hu ↦
    mem_eq_or_ge_of_avoids_201_210_two m j i hi
      (by simpa [gtB_def, List.append_assoc] using hu [2, 0, 1] (by simp))
      (by simpa [gtB_def, List.append_assoc] using hu [2, 1, 0] (by simp))
  have hτj : τ j = 1 := by dsimp [τ]; split_ifs <;> omega
  have hτi : τ i = 0 := by dsimp [τ]; simp
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, z = i ∨ j ≤ z) : ∀ p ∈ patPopD2,
      WordAvoids ((j :: i :: u).map τ) p ↔ WordAvoids (j :: i :: u) p := fun _ _ ↦
    wordAvoids_map_cons_cons_iff hτ_mono (Or.inr le_rfl) (Or.inl rfl) hu
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦
    hτ_mono (hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
      (hdom (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)) hxy) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtB, length_gtCD2, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], z = i ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hjiu : ∀ p ∈ patPopD2, WordAvoids (j :: i :: (s ++ [x])) p :=
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mp
        (by simpa [gtB_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; split_ifs <;> omega, ?_⟩
    have hmapped : ∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: (s ++ [x]).map τ) p := fun p hp ↦ by
      simpa [hτj, hτi] using (hmap_iff (s ++ [x]) hu p hp).mpr (hjiu p hp)
    simpa [gtCD2_def, List.append_assoc] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1 - j)).mpr hmapped
  · intro s hs y hy hay
    simp only [List.length_append, length_gtB, length_gtCD2, List.length_singleton] at hy ⊢
    have hσ_mem : σ y = i ∨ j ≤ σ y := by dsimp [σ]; split_ifs <;> [exact Or.inl rfl; omega]
    have hτσ : τ (σ y) = y := by dsimp [τ, σ]; split_ifs <;> omega
    have hu : ∀ z ∈ s ++ [σ y], z = i ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ hσ_mem)
    have hmapped : ∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: (s ++ [σ y]).map τ) p := by
      simpa [List.append_assoc, hτσ] using
        (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1 - j)).mp
          (by simpa [gtCD2_def, List.append_assoc] using hay)
    have hjiu : ∀ p ∈ patPopD2, WordAvoids (j :: i :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp (by simpa [hτj, hτi] using hmapped p hp)
    refine ⟨by dsimp [σ]; split_ifs <;> omega, hτσ, ?_⟩
    simpa [gtB_def, List.append_assoc] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mpr hjiu

/-- Subtree isomorphism `𝐓_P(b_{m, j} j) ≅ 𝐓_P(b_{m + 1, j})` in `𝐈(120, 201, 210, 1010)`
for `j ≤ m`. -/
theorem subtreeIso_popD2_gtB_append_eq {m j : ℕ} (hjm : j ≤ m) :
    SubtreeIso patPopD2 (gtB m j ++ [j]) (gtB (m + 1) j) := by
  have he1 : gtB m j ++ [j] ∈ invSeqClass (patPopD2 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_patPopD2 m j j⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass_patPopD2 hjm).1, by simp; omega⟩
  have hiff : ∀ u, (∀ p ∈ patPopD2, WordAvoids (gtB m j ++ [j] ++ u) p) ↔
      (∀ p ∈ patPopD2, WordAvoids (gtB (m + 1) j ++ u) p) := fun u ↦ by
    have h1 := avoids_replicate_zero_iff (Finset.Subset.refl _) m (u := j :: j :: u)
    have h2 := avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1) (u := j :: u)
    have hdup : (∀ p ∈ patPopD2, WordAvoids (j :: j :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (j :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) hp).mp (h p hp),
       fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) hp).mpr (h p hp)⟩
    simpa [gtB_def, List.append_assoc] using h1.trans (hdup.trans h2.symm)
  exact subtreeIso_of_sameLength_iff he1 (by simp) hiff

/-- Subtree isomorphism `𝐓_P(b_{m, j} i) ≅ 𝐓_P(b_{m + 1 - j, i - j})` in `𝐈(120, 201, 210, 1010)`
for `j < i ≤ m + 1`. -/
theorem subtreeIso_popD2_gtB_append_gt {m j i : ℕ} (hjm : j ≤ m) (hji : j < i) (him : i ≤ m + 1) :
    SubtreeIso patPopD2 (gtB m j ++ [i]) (gtB (m + 1 - j) (i - j)) := by
  have he1 : gtB m j ++ [i] ∈ invSeqClass (patPopD2 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_patPopD2 m j i⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass_patPopD2 hjm).1, by simpa using him⟩
  let τ : ℕ → ℕ := (· - j)
  let σ : ℕ → ℕ := (· + j)
  have hge : ∀ u, (∀ p ∈ patPopD2, WordAvoids (gtB m j ++ [i] ++ u) p) → ∀ z ∈ u, j ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_120_two m j i hji
      (by simpa [gtB_def, List.append_assoc] using hu [1, 2, 0] (by simp))
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) : ∀ p ∈ patPopD2,
      WordAvoids ((i :: u).map τ) p ↔ WordAvoids (i :: u) p := fun p _ ↦
    wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
      have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hji.le) (hu a)
      have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hji.le) (hu b)
      simp only [τ]; omega) p
  have hstrip_j (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) :
      (∀ p ∈ patPopD2, WordAvoids (j :: i :: u) p) ↔ (∀ p ∈ patPopD2, WordAvoids (i :: u) p) :=
    ⟨fun h p hp ↦ (h p hp).sublist (List.sublist_cons_self j _),
     fun h p hp ↦ (wordAvoids_cons_min_patPopD2
       (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hji.le) (hu z)) hp).mpr (h p hp)⟩
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtB, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hiu := (hstrip_j (s ++ [x]) hu).mp
      ((avoids_replicate_zero_iff (Finset.Subset.refl _) m).mp
        (by simpa [gtB_def, List.append_assoc] using hax))
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtB_def, List.append_assoc, τ] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1 - j)).mpr
        fun p hp ↦ (hmap_iff (s ++ [x]) hu p hp).mpr (hiu p hp)
  · intro s hs y hy hay
    simp only [List.length_append, length_gtB, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hiu : ∀ p ∈ patPopD2, WordAvoids (i :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp <|
        ((avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1 - j)).mp
          (by simpa [gtB_def, List.append_assoc] using hay) p hp |> fun h ↦ by
            simpa [τ, σ, Nat.add_sub_cancel] using h)
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtB_def, List.append_assoc] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mpr ((hstrip_j _ hu).mpr hiu)

/-- Subtree isomorphism `𝐓_P(c_m 0) ≅ 𝐓_P(c_{m + 1})` in `𝐈(120, 201, 210, 1010)` for `1 ≤ m`. -/
theorem subtreeIso_popD2_gtCD2_append_zero {m : ℕ} (hm : 1 ≤ m) :
    SubtreeIso patPopD2 (gtCD2 m ++ [0]) (gtCD2 (m + 1)) := by
  have he1 : gtCD2 m ++ [0] ∈ invSeqClass (patPopD2 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtCD2_append_avoids_patPopD2 m 0⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtCD2_mem_invSeqClass_patPopD2 hm).1, by simp⟩
  have hiff : ∀ u, (∀ p ∈ patPopD2, WordAvoids (gtCD2 m ++ [0] ++ u) p) ↔
      (∀ p ∈ patPopD2, WordAvoids (gtCD2 (m + 1) ++ u) p) := fun u ↦ by
    have h1 := avoids_replicate_zero_iff (Finset.Subset.refl _) m (u := 1 :: 0 :: 0 :: u)
    have h2 := avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1) (u := 1 :: 0 :: u)
    have hdup : (∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: 0 :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := [1]) hp).mp (h p hp),
       fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := [1]) hp).mpr (h p hp)⟩
    simpa [gtCD2_def, List.append_assoc] using h1.trans (hdup.trans h2.symm)
  exact subtreeIso_of_sameLength_iff he1 (by simp) hiff

/-- Subtree isomorphism `𝐓_P(c_m 1) ≅ 𝐓_P(a_{m + 2})` in `𝐈(120, 201, 210, 1010)` for `1 ≤ m`. -/
theorem subtreeIso_popD2_gtCD2_append_one {m : ℕ} (hm : 1 ≤ m) :
    SubtreeIso patPopD2 (gtCD2 m ++ [1]) (gtA (m + 2)) := by
  have he1 : gtCD2 m ++ [1] ∈ invSeqClass (patPopD2 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtCD2_append_avoids_patPopD2 m 1⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtCD2_mem_invSeqClass_patPopD2 hm).1, by simp⟩
  let τ : ℕ → ℕ := (· - 1)
  let σ : ℕ → ℕ := (· + 1)
  have hge : ∀ u, (∀ p ∈ patPopD2, WordAvoids (gtCD2 m ++ [1] ++ u) p) → ∀ z ∈ u, 1 ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_gtC_eq m 1 le_rfl
      (by simpa [gtCD2_def, List.append_assoc] using hu [1, 2, 0] (by simp))
      (by simpa [gtCD2_def, List.append_assoc] using hu [1, 0, 1, 0] (by simp))
  have hiff_u (u : List ℕ) (hu : ∀ z ∈ u, 1 ≤ z) :
      (∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: 1 :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (u.map τ) p) := by
    have h1 : (∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: 1 :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (1 :: 1 :: u) p) :=
      ⟨fun h p hp ↦
        (wordAvoids_skip_unique_pred (j := 1) (k := 1) le_rfl le_rfl hu hp).mp (h p hp),
       fun h p hp ↦
        (wordAvoids_skip_unique_pred (j := 1) (k := 1) le_rfl le_rfl hu hp).mpr (h p hp)⟩
    have h2 : (∀ p ∈ patPopD2, WordAvoids (1 :: 1 :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (1 :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) hp).mp (h p hp),
       fun h p hp ↦ (wordAvoids_dup_patPopD2 (v₁ := []) hp).mpr (h p hp)⟩
    have h3 : (∀ p ∈ patPopD2, WordAvoids (1 :: u) p) ↔ (∀ p ∈ patPopD2, WordAvoids u p) :=
      ⟨fun h p hp ↦ (wordAvoids_cons_min_patPopD2 hu hp).mp (h p hp),
       fun h p hp ↦ (wordAvoids_cons_min_patPopD2 hu hp).mpr (h p hp)⟩
    have h4 : (∀ p ∈ patPopD2, WordAvoids u p) ↔ (∀ p ∈ patPopD2, WordAvoids (u.map τ) p) :=
      ⟨fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := hu a ha; have := hu b hb; simp only [τ]; omega) p).mpr (h p hp),
       fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := hu a ha; have := hu b hb; simp only [τ]; omega) p).mp (h p hp)⟩
    exact h1.trans (h2.trans (h3.trans h4))
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtCD2, length_gtA, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], 1 ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hmap := (hiff_u (s ++ [x]) hu).mp <|
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mp
        (by simpa [gtCD2_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtA_def, List.append_assoc] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 2)).mpr hmap
  · intro s hs y hy hay
    simp only [List.length_append, length_gtCD2, length_gtA, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], 1 ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hmap : ∀ p ∈ patPopD2, WordAvoids ((s ++ [σ y]).map τ) p := by
      simpa [List.append_assoc, τ, σ] using
        (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 2)).mp
          (by simpa [gtA_def, List.append_assoc] using hay)
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtCD2_def, List.append_assoc] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mpr ((hiff_u _ hu).mpr hmap)

/-- Subtree isomorphism `𝐓_P(c_m i) ≅ 𝐓_P(b_{m + 1, i - 1})` in `𝐈(120, 201, 210, 1010)`
for `1 ≤ m` and `1 < i ≤ m + 2`. -/
theorem subtreeIso_popD2_gtCD2_append_gt {m i : ℕ} (hm : 1 ≤ m) (hi : 1 < i) (him : i ≤ m + 2) :
    SubtreeIso patPopD2 (gtCD2 m ++ [i]) (gtB (m + 1) (i - 1)) := by
  have he1 : gtCD2 m ++ [i] ∈ invSeqClass (patPopD2 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtCD2_append_avoids_patPopD2 m i⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtCD2_mem_invSeqClass_patPopD2 hm).1, by simpa using him⟩
  let τ : ℕ → ℕ := (· - 1)
  let σ : ℕ → ℕ := (· + 1)
  have hge : ∀ u, (∀ p ∈ patPopD2, WordAvoids (gtCD2 m ++ [i] ++ u) p) → ∀ z ∈ u, 1 ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_gtC_gt m 1 i hi
      (by simpa [gtCD2_def, List.append_assoc] using hu [1, 2, 0] (by simp))
  have hiff_u (u : List ℕ) (hu : ∀ z ∈ u, 1 ≤ z) :
      (∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: i :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids ((i :: u).map τ) p) := by
    have h1 : (∀ p ∈ patPopD2, WordAvoids (1 :: 0 :: i :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (1 :: i :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_skip_unique_pred (j := 1) le_rfl hi.le hu hp).mp (h p hp),
       fun h p hp ↦ (wordAvoids_skip_unique_pred (j := 1) le_rfl hi.le hu hp).mpr (h p hp)⟩
    have h2 : (∀ p ∈ patPopD2, WordAvoids (1 :: i :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids (i :: u) p) :=
      ⟨fun h p hp ↦ (wordAvoids_cons_min_patPopD2
          (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hi.le) (hu z)) hp).mp (h p hp),
       fun h p hp ↦ (wordAvoids_cons_min_patPopD2
          (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hi.le) (hu z)) hp).mpr (h p hp)⟩
    have h3 : (∀ p ∈ patPopD2, WordAvoids (i :: u) p) ↔
        (∀ p ∈ patPopD2, WordAvoids ((i :: u).map τ) p) :=
      ⟨fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hi.le) (hu a)
          have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hi.le) (hu b)
          simp only [τ]; omega) p).mpr (h p hp),
       fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
          have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hi.le) (hu a)
          have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hi.le) (hu b)
          simp only [τ]; omega) p).mp (h p hp)⟩
    exact h1.trans (h2.trans h3)
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtCD2, length_gtB, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], 1 ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hmap := (hiff_u (s ++ [x]) hu).mp <|
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mp
        (by simpa [gtCD2_def, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtB_def, List.append_assoc, τ] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1)).mpr hmap
  · intro s hs y hy hay
    simp only [List.length_append, length_gtCD2, length_gtB, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], 1 ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hmap : ∀ p ∈ patPopD2, WordAvoids ((i :: (s ++ [σ y])).map τ) p := by
      simpa [List.append_assoc, τ, σ] using
        (avoids_replicate_zero_iff (Finset.Subset.refl _) (m + 1)).mp
          (by simpa [gtB_def, List.append_assoc] using hay)
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtCD2_def, List.append_assoc] using
      (avoids_replicate_zero_iff (Finset.Subset.refl _) m).mpr ((hiff_u _ hu).mpr hmap)

/-- First succession rule for `𝐈(120, 201, 210, 1010)`:
`a_m ⇝ a_{m+1}, b_{m, 1}, ..., b_{m, m}`. -/
theorem succession_rule_popD2_gtA (m : ℕ) :
    SuccessionRule patPopD2 (gtA m) (gtA (m + 1) :: (List.Ico 1 (m + 1)).map (gtB m)) := by
  rw [successionRule_iff, treeChildren_popD2_gtA]
  exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ SubtreeIso.refl patPopD2 _⟩

/-- Second succession rule for `𝐈(120, 201, 210, 1010)`:
`b_{m, j} ⇝ (c_{m+1-j})^j, b_{m+1, j}, b_{m+1-j, 1}, ..., b_{m+1-j, m+1-j}` for `j ≤ m`. -/
theorem succession_rule_popD2_gtB {m j : ℕ} (hjm : j ≤ m) :
    SuccessionRule patPopD2 (gtB m j)
      (List.replicate j (gtCD2 (m + 1 - j)) ++ [gtB (m + 1) j] ++
        (List.Ico 1 (m + 2 - j)).map (gtB (m + 1 - j))) := by
  rw [successionRule_iff, treeChildren_popD2_gtB]
  have hsplit : List.range (m + 2) = List.range j ++ [j] ++ List.Ico (j + 1) (m + 2) := by
    rw [← List.Ico.zero_bot, ← List.Ico.zero_bot, List.append_assoc, List.singleton_append,
      ← List.Ico.eq_cons (by omega : j < m + 2),
      List.Ico.append_consecutive (by omega) (by omega)]
  rw [hsplit, List.map_append, List.map_append, List.map_singleton]
  refine forall₂_append_rel
    (forall₂_append_rel ?_ (.cons (subtreeIso_popD2_gtB_append_eq hjm) .nil)) ?_
  · rw [List.forall₂_iff_get]; refine ⟨by simp, fun r hr₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact subtreeIso_popD2_gtB_append_lt hjm (by simpa using hr₁)
  · have hico : List.Ico (j + 1) (m + 2) = (List.Ico 1 (m + 2 - j)).map (j + ·) := by
      rw [List.Ico.map_add, show 1 + j = j + 1 by omega, show m + 2 - j + j = m + 2 by omega]
    rw [hico, List.map_map, List.forall₂_iff_get]; refine ⟨by simp, fun r _ hr₂ ↦ ?_⟩
    have hr' : r < (List.Ico 1 (m + 2 - j)).length := by simpa using hr₂
    have hmem := List.Ico.mem.mp (List.getElem_mem hr')
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
    simpa [Nat.add_sub_cancel_left] using
      subtreeIso_popD2_gtB_append_gt hjm (i := j + (List.Ico 1 (m + 2 - j))[r]'hr')
        (by omega) (by omega)

/-- Third succession rule for `𝐈(120, 201, 210, 1010)`:
`c_m ⇝ c_{m+1}, a_{m+2}, b_{m+1, 1}, ..., b_{m+1, m+1}` for `1 ≤ m`. -/
theorem succession_rule_popD2_gtCD2 {m : ℕ} (hm : 1 ≤ m) :
    SuccessionRule patPopD2 (gtCD2 m)
      (gtCD2 (m + 1) :: gtA (m + 2) :: (List.Ico 1 (m + 2)).map (gtB (m + 1))) := by
  rw [successionRule_iff, treeChildren_popD2_gtCD2]
  have hsplit : List.range (m + 3) = 0 :: 1 :: List.Ico 2 (m + 3) := by
    rw [← List.Ico.zero_bot, List.Ico.eq_cons (by omega : 0 < m + 3),
      List.Ico.eq_cons (by omega : 1 < m + 3)]
  rw [hsplit, List.map_cons, List.map_cons]
  refine .cons (subtreeIso_popD2_gtCD2_append_zero hm)
    (.cons (subtreeIso_popD2_gtCD2_append_one hm) ?_)
  have hico : List.Ico 2 (m + 3) = (List.Ico 1 (m + 2)).map (1 + ·) := by
    rw [List.Ico.map_add]
  rw [hico, List.map_map, List.forall₂_iff_get]; refine ⟨by simp, fun r _ hr₂ ↦ ?_⟩
  have hr' : r < (List.Ico 1 (m + 2)).length := by simpa using hr₂
  have hmem := List.Ico.mem.mp (List.getElem_mem hr')
  simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
  simpa [Nat.add_sub_cancel_left] using
    subtreeIso_popD2_gtCD2_append_gt hm (i := 1 + (List.Ico 1 (m + 2))[r]'hr')
      (by omega) (by omega)

end Papers.arxiv_2401_06662

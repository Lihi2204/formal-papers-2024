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

public import Papers.arxiv_2401_06662.Defs
public import Mathlib.Data.List.Intervals
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generating Tree and Catalytic Functional Equations for `𝐈(120, 201, 210)`

Formalizes the generating tree `𝐓'` and catalytic power-series equations `(eqA1)`–`(eqA8)` in
Section 4.1 of *Sorting inversion sequences* (`arXiv:2401.06662v6`)
under standard Lean axioms.

## Main declarations

- **Generating tree and succession rules**: `pat210`, `gtA`, `gtB`, `gtA_mem_invSeqClass`,
  `gtB_mem_invSeqClass`, `subtreeIso_gtB_append_lt`, `subtreeIso_gtB_append_eq`,
  `subtreeIso_gtB_append_gt`, `succession_rule_gtA`, `succession_rule_gtB`.
- **Subtree generating functions and catalytic equations (`eqA1`–`eqA8`)**: `gfA210`, `gfB210`,
  `coeff_gfA210_one`, `coeff_gfA210_one_canonical`, `eq_a1`, `eq_a2`, `seriesA210`,
  `seriesBOne210`, `seriesC210`, `seriesB210`, `eq_a3`, `eq_a4`, `eq_a5`, `gfB210_shift_diff`,
  `eq_a6`, `eq_a7`, `kernelPolyV`, `rhsKernelPolyV`, `eq_a8`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6):
- Section 4.1, lines 733–773 (, Lemma 4.2): `pat210`, `gtA`, `gtB`,
  `subtreeIso_gtB_append_lt`, `subtreeIso_gtB_append_eq`, `subtreeIso_gtB_append_gt`,
  `succession_rule_gtA`, `succession_rule_gtB`.
- Section 4.1, lines 775–812 (–): `gfA210`, `gfB210`,
  `coeff_gfA210_one`, `coeff_gfA210_one_canonical`, `eq_a1`, `eq_a2`, `seriesA210`,
  `seriesBOne210`, `seriesC210`, `seriesB210`, `eq_a3`, `eq_a4`, `eq_a5`, `gfB210_shift_diff`,
  `eq_a6`, `eq_a7`, `kernelPolyV`, `rhsKernelPolyV`, `eq_a8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

/-! ### 1. Generating tree `T'` for `pat210 := {[1, 2, 0], [2, 0, 1], [2, 1, 0]}` -/

/-- The pattern basis `{120, 201, 210}` characterizing `(2, 1)`-pop-stack depth-2 sortable
inversion sequences. -/
def pat210 : Finset (List ℕ) := {[1, 2, 0], [2, 0, 1], [2, 1, 0]}

theorem pat210_def : pat210 = {[1, 2, 0], [2, 0, 1], [2, 1, 0]} := rfl

@[simp, grind =] theorem mem_pat210_iff {p : List ℕ} :
    p ∈ pat210 ↔ p = [1, 2, 0] ∨ p = [2, 0, 1] ∨ p = [2, 1, 0] := by simp [pat210]

theorem avoids_pat210_iff {w : List ℕ} :
    (∀ p ∈ pat210, WordAvoids w p) ↔
      WordAvoids w [1, 2, 0] ∧ WordAvoids w [2, 0, 1] ∧ WordAvoids w [2, 1, 0] := by simp

/-- Generating-tree label `a_m = 0^m`. -/
def gtA (m : ℕ) : List ℕ := List.replicate m 0

theorem gtA_def (m : ℕ) : gtA m = List.replicate m 0 := rfl

@[simp, grind =] theorem length_gtA (m : ℕ) : (gtA m).length = m := by simp [gtA]

/-- Generating-tree label `b_{m, j} = 0^m j`. -/
def gtB (m j : ℕ) : List ℕ := List.replicate m 0 ++ [j]

theorem gtB_def (m j : ℕ) : gtB m j = List.replicate m 0 ++ [j] := rfl

@[simp, grind =] theorem length_gtB (m j : ℕ) : (gtB m j).length = m + 1 := by simp [gtB]

private lemma pat210_prop {p : List ℕ} (hp : p ∈ pat210) :
    ∃ hlen : p.length = 3, p[2]'(by omega) < p[0]'(by omega) ∧
      p[0]'(by omega) ≠ p[1]'(by omega) ∧ p[1]'(by omega) ≠ p[2]'(by omega) := by
  rcases mem_pat210_iff.mp hp with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

private lemma getElem_cons_pred {α : Type*} (a : α) (u : List α) {k : Fin (a :: u).length}
    (hk : k ≠ 0) : (a :: u)[k.1] = u[(k.pred hk).1] :=
  match k with | ⟨0, _⟩ => absurd rfl hk | ⟨_ + 1, _⟩ => rfl

private lemma wordAvoids_cons_min {a : ℕ} {u p : List ℕ} (ha : ∀ x ∈ u, a ≤ x)
    (hp : p ∈ pat210) (hu : WordAvoids u p) : WordAvoids (a :: u) p := by
  rintro ⟨f, hf, hord⟩; obtain ⟨hlen, h20, _, _⟩ := pat210_prop hp
  have hf0_ne : f ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ by
    have hlt := (hord ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h20
    have hf2 : f ⟨2, by omega⟩ ≠ 0 := Fin.pos_iff_ne_zero.mp
      (h0 ▸ hf (by simp : (⟨0, by omega⟩ : Fin p.length) < ⟨2, by omega⟩))
    have ha_le := ha _ (List.getElem_mem ((f ⟨2, by omega⟩).pred hf2).isLt)
    have hw0 : (a :: u)[(f ⟨0, by omega⟩).1] = a := by simp [h0]
    have hw2 := getElem_cons_pred a u hf2; omega
  have hpos : ∀ i : Fin p.length, f i ≠ 0 := fun i ↦ Fin.pos_iff_ne_zero.mp (lt_of_lt_of_le
    (Fin.pos_iff_ne_zero.mpr hf0_ne) (hf.monotone (Nat.zero_le _)))
  apply hu; refine ⟨fun i ↦ (f i).pred (hpos i), fun _ _ h ↦ Fin.pred_lt_pred_iff.mpr (hf h),
    fun i j ↦ ?_⟩
  rw [← getElem_cons_pred a u (hpos i), ← getElem_cons_pred a u (hpos j)]; exact hord i j

private lemma avoids_pat210_replicate_zero {w : List ℕ} (m : ℕ)
    (hw : ∀ p ∈ pat210, WordAvoids w p) :
    ∀ p ∈ pat210, WordAvoids (List.replicate m 0 ++ w) p := by
  induction m with
  | zero => simpa using hw
  | succ m ih => intro p hp; simpa [List.replicate_succ] using
      wordAvoids_cons_min (fun _ _ ↦ Nat.zero_le _) hp (ih p hp)

private lemma avoids_pat210_of_length_le_two {w : List ℕ} (hw : w.length ≤ 2) :
    ∀ p ∈ pat210, WordAvoids w p := fun p hp ↦ wordAvoids_of_length_lt <| by
  rcases mem_pat210_iff.mp hp with rfl | rfl | rfl <;> simp <;> omega

theorem gtA_avoids_pat210 (m : ℕ) : ∀ p ∈ pat210, WordAvoids (gtA m) p := by
  simpa [gtA] using avoids_pat210_replicate_zero m (w := [])
    (avoids_pat210_of_length_le_two (by simp))

theorem gtB_avoids_pat210 (m j : ℕ) : ∀ p ∈ pat210, WordAvoids (gtB m j) p :=
  avoids_pat210_replicate_zero m (avoids_pat210_of_length_le_two (by simp))

theorem gtA_mem_invSeqClass (m : ℕ) : gtA m ∈ invSeqClass (pat210 : Set (List ℕ)) :=
  mem_invSeqClass.mpr ⟨isInversionSeq_replicate_zero m, gtA_avoids_pat210 m⟩

theorem gtB_mem_invSeqClass {m j : ℕ} (hjm : j ≤ m) :
    gtB m j ∈ invSeqClass (pat210 : Set (List ℕ)) := by
  refine mem_invSeqClass.mpr ⟨?_, gtB_avoids_pat210 m j⟩
  rw [gtB, isInversionSeq_append_singleton_iff]; exact ⟨isInversionSeq_replicate_zero m, by simpa⟩

theorem gtB_append_avoids_pat210 (m j k : ℕ) :
    ∀ p ∈ pat210, WordAvoids (gtB m j ++ [k]) p := by
  rw [gtB, List.append_assoc]
  exact avoids_pat210_replicate_zero m (avoids_pat210_of_length_le_two (by simp))

theorem treeChildren_gtA (m : ℕ) :
    treeChildren pat210 (gtA m) = gtA (m + 1) :: (List.Ico 1 (m + 1)).map (gtB m) := by
  rw [treeChildren_def, length_gtA, List.filter_eq_self.mpr fun e' he' ↦ by
    simp only [List.mem_map, List.mem_range] at he'; rcases he' with ⟨j, _, rfl⟩
    exact decide_eq_true (if hj : j = 0 then by
      simpa [hj, gtA, List.replicate_succ'] using gtA_avoids_pat210 (m + 1)
    else gtB_avoids_pat210 m j)]
  rw [← List.Ico.zero_bot, List.Ico.eq_cons (by omega : 0 < m + 1), List.map_cons]
  congr 1; simp [gtA, List.replicate_succ']

theorem treeChildren_gtB (m j : ℕ) :
    treeChildren pat210 (gtB m j) = (List.range (m + 2)).map (fun k ↦ gtB m j ++ [k]) := by
  rw [treeChildren_def, length_gtB, List.filter_eq_self]; intro e' he'
  simp only [List.mem_map, List.mem_range] at he'
  rcases he' with ⟨k, _, rfl⟩; exact decide_eq_true (gtB_append_avoids_pat210 m j k)

private def idxSkip1 (n : ℕ) : ℕ := if n = 0 then 0 else n - 1

private lemma idxSkip1_lt {a b : ℕ} {u : List ℕ} {n : ℕ} (hn : n < (a :: b :: u).length) :
    idxSkip1 n < (a :: u).length := by
  simp only [idxSkip1]
  split_ifs <;> [simp; (simp at hn ⊢; omega)]

private lemma getElem_idxSkip1 {a b : ℕ} {u : List ℕ} {n : ℕ} (hn1 : n ≠ 1)
    (hn : n < (a :: b :: u).length) : (a :: u)[idxSkip1 n]'(idxSkip1_lt hn) = (a :: b :: u)[n] :=
  match n with | 0 => by simp [idxSkip1] | 1 => absurd rfl hn1 | _ + 2 => by simp [idxSkip1]

private lemma getElem_cons_cons_mem {a b : ℕ} {u : List ℕ} {n : ℕ} (hn2 : 2 ≤ n)
    (hn : n < (a :: b :: u).length) : (a :: b :: u)[n] ∈ u :=
  match n with | 0 => by omega | 1 => by omega | _ + 2 => List.getElem_mem (by simp at hn; omega)

private lemma wordAvoids_cons_skip1 {a b : ℕ} {u p : List ℕ}
    (h1 : ∀ f : Fin p.length → Fin (a :: b :: u).length, StrictMono f →
      (∀ i j, (a :: b :: u)[(f i).1] < (a :: b :: u)[(f j).1] ↔ p[i.1] < p[j.1]) →
      ∀ i, (f i).1 ≠ 1) (hu : WordAvoids (a :: u) p) : WordAvoids (a :: b :: u) p := by
  rintro ⟨f, hf, hord⟩; have hne := h1 f hf hord
  let g : Fin p.length → Fin (a :: u).length := fun i ↦ ⟨idxSkip1 (f i).1, idxSkip1_lt (f i).isLt⟩
  apply hu; refine ⟨g, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have := hf hij; have := hne j; simp only [g, idxSkip1, Fin.lt_def]; split_ifs <;> omega
  · rw [getElem_idxSkip1 (hne i) (f i).isLt, getElem_idxSkip1 (hne j) (f j).isLt]; exact hord i j

private lemma getElem_rep_two (m j k : ℕ) (u : List ℕ) {r : ℕ} (hr : r < u.length) :
    (List.replicate m 0 ++ j :: k :: u).length = m + 2 + u.length ∧
      (List.replicate m 0 ++ j :: k :: u)[m]'(by simp) = j ∧
      (List.replicate m 0 ++ j :: k :: u)[m + 1]'(by simp) = k ∧
      (List.replicate m 0 ++ j :: k :: u)[m + 2 + r]'(by simp; omega) = u[r] := by
  refine ⟨by simp; omega, by rw [List.getElem_append_right (by simp)]; simp,
    by rw [List.getElem_append_right (by simp)]; simp, ?_⟩
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_replicate, show m + 2 + r - m = r + 2 by omega]; rfl

private lemma mem_eq_or_ge_of_avoids_gtB_lt {m j k : ℕ} (hk : k < j) {u : List ℕ}
    (h201 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [2, 0, 1])
    (h210 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [2, 1, 0]) :
    ∀ z ∈ u, z = k ∨ j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hnot
  obtain ⟨_, h1, h2, h3⟩ := getElem_rep_two m j k u hr
  rcases lt_trichotomy u[r] k with hlt | heq | hgt
  · apply wordAvoids_210_iff.mp h210 m (m + 1) (m + 2 + r) (by omega) (by omega) (by omega)
    rw [h1, h2, h3]; exact ⟨hlt, hk⟩
  · exact hnot (Or.inl heq)
  · apply wordAvoids_201_iff.mp h201 m (m + 1) (m + 2 + r) (by omega) (by omega) (by omega)
    rw [h1, h2, h3]; exact ⟨hgt, by omega⟩

private lemma avoids_pat210_gtB_lt_iff {m j k : ℕ} (hk : k < j) {u : List ℕ}
    (hu : ∀ z ∈ u, z = k ∨ j ≤ z) :
    (∀ p ∈ pat210, WordAvoids (List.replicate m 0 ++ j :: k :: u) p) ↔
      (∀ p ∈ pat210, WordAvoids (j :: u) p) := by
  refine ⟨fun h p hp ↦ (h p hp).sublist (by simp),
    fun h ↦ avoids_pat210_replicate_zero m fun p hp ↦ wordAvoids_cons_skip1 (fun f hf hord i ↦ by
      obtain ⟨hlen, h20, _, h12⟩ := pat210_prop hp
      have h01 := hf (by simp : (⟨0, by omega⟩ : Fin p.length) < ⟨1, by omega⟩)
      have h12' := hf (by simp : (⟨1, by omega⟩ : Fin p.length) < ⟨2, by omega⟩)
      have h02 := hf (by simp : (⟨0, by omega⟩ : Fin p.length) < ⟨2, by omega⟩)
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hi0 | hi1 | hi2
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; intro hf0
        have hz := hu _ (getElem_cons_cons_mem (by omega) (f ⟨2, by omega⟩).isLt)
        have hlt := (hord ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h20
        have hw0 : (j :: k :: u)[(f ⟨0, by omega⟩).1] = k := by simp [hf0]
        omega
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; intro hf1
        have hf0 : (f ⟨0, by omega⟩).1 = 0 := by omega
        have hz := hu _ (getElem_cons_cons_mem (by omega) (f ⟨2, by omega⟩).isLt)
        have hw0 : (j :: k :: u)[(f ⟨0, by omega⟩).1] = j := by simp [hf0]
        have hw1 : (j :: k :: u)[(f ⟨1, by omega⟩).1] = k := by simp [hf1]
        have hlt20 := (hord ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h20
        rcases hz with heq | hge
        · rcases lt_or_gt_of_ne h12 with hlt | hlt <;>
            [have := (hord ⟨1, by omega⟩ ⟨2, by omega⟩).mpr hlt;
             have := (hord ⟨2, by omega⟩ ⟨1, by omega⟩).mpr hlt] <;> omega
        · omega
      · rw [show i = ⟨2, by omega⟩ from Fin.ext hi2]; omega) (h p hp)⟩

/-- Subtree isomorphism `𝐓(b_{m, j} k) ≅ 𝐓(b_{m + 2 - j, 1})` for `0 ≤ k < j` and `1 ≤ j ≤ m`. -/
theorem subtreeIso_gtB_append_lt {m j k : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hk : k < j) :
    SubtreeIso pat210 (gtB m j ++ [k]) (gtB (m + 2 - j) 1) := by
  have he1 : gtB m j ++ [k] ∈ invSeqClass (pat210 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_pat210 m j k⟩
    rw [isInversionSeq_append_singleton_iff]; exact ⟨(gtB_mem_invSeqClass hjm).1, by simp; omega⟩
  let τ : ℕ → ℕ := fun x ↦ if x = k then 0 else x + 1 - j
  let σ : ℕ → ℕ := fun y ↦ if y = 0 then k else y + j - 1
  have hτ_mono : ∀ ⦃x y : ℕ⦄, (x = k ∨ j ≤ x) → (y = k ∨ j ≤ y) → x < y → τ x < τ y :=
    fun _ _ hx hy hxy ↦ by dsimp [τ]; rcases hx with rfl | _ <;> rcases hy with rfl | _ <;>
      split_ifs <;> omega
  have hdom : ∀ u, (∀ p ∈ pat210, WordAvoids (gtB m j ++ [k] ++ u) p) →
      ∀ z ∈ u, z = k ∨ j ≤ z := fun u hu ↦ by
    have hav := avoids_pat210_iff.mp hu
    exact mem_eq_or_ge_of_avoids_gtB_lt (m := m) hk
      (by simpa [gtB, List.append_assoc] using hav.2.1)
      (by simpa [gtB, List.append_assoc] using hav.2.2)
  have hτj : τ j = 1 := by dsimp [τ]; split_ifs <;> omega
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, z = k ∨ j ≤ z) : ∀ p ∈ pat210,
      WordAvoids ((j :: u).map τ) p ↔ WordAvoids (j :: u) p := fun p _ ↦
    wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ hτ_mono
      ((List.mem_cons.mp ha).elim (fun h ↦ Or.inr h.symm.le) (hu a))
      ((List.mem_cons.mp hb).elim (fun h ↦ Or.inr h.symm.le) (hu b)) hab) p
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦
    hτ_mono (hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
      (hdom (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)) hxy) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtB, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], z = k ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hdom (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hju := (avoids_pat210_gtB_lt_iff hk hu).mp (by simpa [gtB, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; split_ifs <;> omega, ?_⟩
    simpa [gtB, List.append_assoc, hτj] using avoids_pat210_replicate_zero (m + 2 - j)
      fun p hp ↦ (hmap_iff (s ++ [x]) hu p hp).mpr (hju p hp)
  · intro s hs y hy hay; simp only [List.length_append, length_gtB, List.length_singleton] at hy ⊢
    have hσ_mem : σ y = k ∨ j ≤ σ y := (eq_or_ne y 0).elim
      (fun h ↦ Or.inl (by simp [σ, h])) (fun h ↦ Or.inr (by simp [σ, h]; omega))
    have hτσ : τ (σ y) = y := by dsimp [τ, σ]; split_ifs <;> omega
    have hu : ∀ z ∈ s ++ [σ y], z = k ∨ j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hdom s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ hσ_mem)
    have hju : ∀ p ∈ pat210, WordAvoids (j :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp ((hay p hp).sublist (by
        simp only [List.map_cons, List.map_append, List.map_nil, hτj, hτσ, gtB,
          List.append_assoc]; exact List.sublist_append_right _ _))
    refine ⟨by dsimp [σ]; split_ifs <;> omega, hτσ, ?_⟩
    simpa [gtB, List.append_assoc] using (avoids_pat210_gtB_lt_iff hk hu).mpr hju

private lemma getElem_dup_head (j : ℕ) (u : List ℕ) {n : ℕ} (hn : n < (j :: j :: u).length) :
    (j :: u)[n - 1]'(by simp at hn ⊢; omega) = (j :: j :: u)[n] :=
  match n with | 0 => rfl | 1 => rfl | _ + 2 => rfl

private lemma avoids_pat210_gtB_eq_iff {m j : ℕ} {u : List ℕ} :
    (∀ p ∈ pat210, WordAvoids (gtB m j ++ [j] ++ u) p) ↔
      (∀ p ∈ pat210, WordAvoids (gtB (m + 1) j ++ u) p) := by
  have h1 : (∀ p ∈ pat210, WordAvoids (gtB m j ++ [j] ++ u) p) ↔
      (∀ p ∈ pat210, WordAvoids (j :: u) p) := by
    refine ⟨fun h p hp ↦ (h p hp).sublist (by simp [gtB, List.append_assoc]), fun h ↦ ?_⟩
    have hjj : ∀ p ∈ pat210, WordAvoids (j :: j :: u) p := fun p hp ⟨f, hf, hord⟩ ↦ by
      obtain ⟨hlen, _, hp01, _⟩ := pat210_prop hp
      have hnot01 : ¬ ((f ⟨0, by omega⟩).1 = 0 ∧ (f ⟨1, by omega⟩).1 = 1) := fun ⟨h0, h1⟩ ↦ by
        have hw : (j :: j :: u)[(f ⟨0, by omega⟩).1] = (j :: j :: u)[(f ⟨1, by omega⟩).1] := by
          simp [h0, h1]
        rcases lt_or_gt_of_ne hp01 with hp_lt | hp_lt <;>
          [have := (hord ⟨0, by omega⟩ ⟨1, by omega⟩).mpr hp_lt;
           have := (hord ⟨1, by omega⟩ ⟨0, by omega⟩).mpr hp_lt] <;> omega
      let g : Fin p.length → Fin (j :: u).length :=
        fun i ↦ ⟨(f i).1 - 1, by have := (f i).isLt; simp at this ⊢; omega⟩
      apply h p hp; refine ⟨g, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
      · have hfab : (f a).1 < (f b).1 := hf hab
        have hne01 : ¬((f a).1 = 0 ∧ (f b).1 = 1) := fun ⟨ha0, hb1⟩ ↦ by
          have ha' : a.1 = 0 := by
            by_contra hne
            have := Fin.lt_def.mp (hf (Fin.lt_def.mpr (by omega : (0 : ℕ) < a.1) :
              (⟨0, by omega⟩ : Fin p.length) < a))
            omega
          have hb' : b.1 = 1 := by
            by_contra hne
            have h0 := Fin.lt_def.mp (hf (by simp : (⟨0, by omega⟩ : Fin p.length) < ⟨1, by omega⟩))
            have h1 := Fin.lt_def.mp (hf (Fin.lt_def.mpr (by omega : (1 : ℕ) < b.1) :
              (⟨1, by omega⟩ : Fin p.length) < b))
            omega
          have ha'' : a = ⟨0, by omega⟩ := Fin.ext ha'
          have hb'' : b = ⟨1, by omega⟩ := Fin.ext hb'
          rw [ha''] at ha0; rw [hb''] at hb1
          exact hnot01 ⟨ha0, hb1⟩
        simp only [g, Fin.lt_def]; omega
      · rw [getElem_dup_head j u (f a).isLt, getElem_dup_head j u (f b).isLt]; exact hord a b
    simpa [gtB, List.append_assoc] using avoids_pat210_replicate_zero m hjj
  have h2 : (∀ p ∈ pat210, WordAvoids (gtB (m + 1) j ++ u) p) ↔
      (∀ p ∈ pat210, WordAvoids (j :: u) p) :=
    ⟨fun h p hp ↦ (h p hp).sublist (by simp [gtB, List.append_assoc]),
     fun h ↦ by simpa [gtB, List.append_assoc] using avoids_pat210_replicate_zero (m + 1) h⟩
  exact h1.trans h2.symm

/-- Subtree isomorphism `𝐓(b_{m, j} j) ≅ 𝐓(b_{m + 1, j})` for `j ≤ m`. -/
theorem subtreeIso_gtB_append_eq {m j : ℕ} (hjm : j ≤ m) :
    SubtreeIso pat210 (gtB m j ++ [j]) (gtB (m + 1) j) := by
  have he1 : gtB m j ++ [j] ∈ invSeqClass (pat210 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_pat210 m j j⟩
    rw [isInversionSeq_append_singleton_iff]; exact ⟨(gtB_mem_invSeqClass hjm).1, by simp; omega⟩
  refine SubtreeIso.of_letterMap he1 id id (fun _ _ _ _ _ _ _ _ h ↦ h) ?_ ?_
  · intro s _ x hx hax; refine ⟨by simpa [length_gtB] using hx, ?_⟩
    simpa [List.map_id, List.append_assoc] using
      avoids_pat210_gtB_eq_iff.mp (by simpa [List.append_assoc] using hax)
  · intro s _ y hy hay; refine ⟨by simpa [length_gtB] using hy, rfl, ?_⟩
    simpa [List.append_assoc] using
      avoids_pat210_gtB_eq_iff.mpr (by simpa [List.map_id, List.append_assoc] using hay)

private lemma mem_ge_of_avoids_gtB_gt {m j k : ℕ} (hjk : j < k) {u : List ℕ}
    (h120 : WordAvoids (List.replicate m 0 ++ j :: k :: u) [1, 2, 0]) : ∀ z ∈ u, j ≤ z := by
  intro z hz; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz; by_contra hlt
  obtain ⟨_, h1, h2, h3⟩ := getElem_rep_two m j k u hr
  apply wordAvoids_120_iff.mp h120 m (m + 1) (m + 2 + r) (by omega) (by omega) (by omega)
  rw [h1, h2, h3]; exact ⟨Nat.lt_of_not_ge hlt, hjk⟩

private lemma avoids_pat210_gtB_gt_iff {m j k : ℕ} (hjk : j < k) {u : List ℕ}
    (hu : ∀ z ∈ u, j ≤ z) :
    (∀ p ∈ pat210, WordAvoids (List.replicate m 0 ++ j :: k :: u) p) ↔
      (∀ p ∈ pat210, WordAvoids (k :: u) p) :=
  ⟨fun h p hp ↦ (h p hp).sublist (by simp), fun h ↦ avoids_pat210_replicate_zero m fun p hp ↦
    wordAvoids_cons_min (fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hjk.le) (hu z))
      hp (h p hp)⟩

/-- Subtree isomorphism `𝐓(b_{m, j} k) ≅ 𝐓(b_{m + 1 - j, k - j})` for `j < k ≤ m + 1`. -/
theorem subtreeIso_gtB_append_gt {m j k : ℕ} (hjm : j ≤ m) (hjk : j < k) (hkm : k ≤ m + 1) :
    SubtreeIso pat210 (gtB m j ++ [k]) (gtB (m + 1 - j) (k - j)) := by
  have he1 : gtB m j ++ [k] ∈ invSeqClass (pat210 : Set (List ℕ)) := by
    refine mem_invSeqClass.mpr ⟨?_, gtB_append_avoids_pat210 m j k⟩
    rw [isInversionSeq_append_singleton_iff]
    exact ⟨(gtB_mem_invSeqClass hjm).1, by simpa using hkm⟩
  let τ : ℕ → ℕ := fun x ↦ x - j
  let σ : ℕ → ℕ := fun y ↦ y + j
  have hge : ∀ u, (∀ p ∈ pat210, WordAvoids (gtB m j ++ [k] ++ u) p) → ∀ z ∈ u, j ≤ z :=
    fun u hu ↦ mem_ge_of_avoids_gtB_gt (m := m) hjk
      (by simpa [gtB, List.append_assoc] using (avoids_pat210_iff.mp hu).1)
  have hmap_iff (u : List ℕ) (hu : ∀ z ∈ u, j ≤ z) : ∀ p ∈ pat210,
      WordAvoids ((k :: u).map τ) p ↔ WordAvoids (k :: u) p := fun p _ ↦
    wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
      have := (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hjk.le) (hu a)
      have := (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hjk.le) (hu b)
      simp only [τ]; omega) p
  refine SubtreeIso.of_letterMap he1 τ σ (fun s _ x y _ _ hax hay hxy ↦ by
    have := hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp)
    have := hge (s ++ [y]) (by simpa [List.append_assoc] using hay) y (by simp)
    simp only [τ]; omega) ?_ ?_
  · intro s hs x hx hax
    simp only [List.length_append, length_gtB, List.length_singleton] at hx ⊢
    have hu : ∀ z ∈ s ++ [x], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸
        hge (s ++ [x]) (by simpa [List.append_assoc] using hax) x (by simp))
    have hku := (avoids_pat210_gtB_gt_iff hjk hu).mp (by simpa [gtB, List.append_assoc] using hax)
    refine ⟨by dsimp [τ]; omega, ?_⟩
    simpa [gtB, List.append_assoc, τ] using avoids_pat210_replicate_zero (m + 1 - j)
      fun p hp ↦ (hmap_iff (s ++ [x]) hu p hp).mpr (hku p hp)
  · intro s hs y hy hay; simp only [List.length_append, length_gtB, List.length_singleton] at hy ⊢
    have hu : ∀ z ∈ s ++ [σ y], j ≤ z := fun z hz ↦ (List.mem_append.mp hz).elim
      (hge s (mem_invSeqClass.mp hs).2 z) (fun h ↦ List.mem_singleton.mp h ▸ by simp [σ])
    have hku : ∀ p ∈ pat210, WordAvoids (k :: (s ++ [σ y])) p := fun p hp ↦
      (hmap_iff (s ++ [σ y]) hu p hp).mp ((hay p hp).sublist (by
        simp only [List.map_cons, List.map_append, List.map_nil, gtB, List.append_assoc,
          τ, σ, Nat.add_sub_cancel]; exact List.sublist_append_right _ _))
    refine ⟨by dsimp [σ]; omega, by simp [τ, σ], ?_⟩
    simpa [gtB, List.append_assoc] using (avoids_pat210_gtB_gt_iff hjk hu).mpr hku

private lemma forall₂_append_of {α β : Type*} {R : α → β → Prop} {l₁ r₁ : List α}
    {l₂ r₂ : List β} (hl : List.Forall₂ R l₁ l₂) (hr : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction hl with | nil => exact hr | cons a _ ih => exact .cons a ih

/-- First succession rule for `pat210`: `a_m ⇝ a_{m+1}, b_{m,1}, ..., b_{m,m}`. -/
theorem succession_rule_gtA (m : ℕ) :
    SuccessionRule pat210 (gtA m) (gtA (m + 1) :: (List.Ico 1 (m + 1)).map (gtB m)) := by
  rw [successionRule_iff, treeChildren_gtA]
  exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ SubtreeIso.refl pat210 _⟩

/-- Second succession rule for `pat210`:
`b_{m,j} ⇝ (b_{m+2-j,1})^j, b_{m+1,j}, b_{m+1-j,1}, ..., b_{m+1-j, m+1-j}` for `1 ≤ j ≤ m`. -/
theorem succession_rule_gtB {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    SuccessionRule pat210 (gtB m j)
      (List.replicate j (gtB (m + 2 - j) 1) ++ [gtB (m + 1) j] ++
        (List.Ico 1 (m + 2 - j)).map (gtB (m + 1 - j))) := by
  rw [successionRule_iff, treeChildren_gtB]
  have hsplit : List.range (m + 2) = List.range j ++ [j] ++ List.Ico (j + 1) (m + 2) := by
    rw [← List.Ico.zero_bot, ← List.Ico.zero_bot, List.append_assoc, List.singleton_append,
      ← List.Ico.eq_cons (by omega : j < m + 2),
      List.Ico.append_consecutive (by omega) (by omega)]
  rw [hsplit, List.map_append, List.map_append, List.map_singleton]
  refine forall₂_append_of (forall₂_append_of ?_ (.cons (subtreeIso_gtB_append_eq hjm) .nil)) ?_
  · rw [List.forall₂_iff_get]; refine ⟨by simp, fun i hi₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact subtreeIso_gtB_append_lt hj hjm (by simpa using hi₁)
  · have hico : List.Ico (j + 1) (m + 2) = (List.Ico 1 (m + 2 - j)).map (j + ·) := by
      rw [List.Ico.map_add, show 1 + j = j + 1 by omega, show m + 2 - j + j = m + 2 by omega]
    rw [hico, List.map_map, List.forall₂_iff_get]; refine ⟨by simp, fun i _ hi₂ ↦ ?_⟩
    have hi' : i < (List.Ico 1 (m + 2 - j)).length := by simpa using hi₂
    have hmem := List.Ico.mem.mp (List.getElem_mem hi')
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
    simpa [Nat.add_sub_cancel_left] using
      subtreeIso_gtB_append_gt hjm (k := j + (List.Ico 1 (m + 2 - j))[i]'hi')
        (by omega) (by omega)

/-! ### 2. Subtree generating function recurrences `eqA1` and `eqA2` -/

/-- Generating function `A_m(x)` for the subtree rooted at `a_m = 0^m`. -/
noncomputable def gfA210 (m : ℕ) : PowerSeries ℚ := subtreeGF pat210 (gtA m)

theorem gfA210_def (m : ℕ) : gfA210 m = subtreeGF pat210 (gtA m) := rfl

@[simp, grind =] theorem constantCoeff_gfA210 (m : ℕ) :
    PowerSeries.constantCoeff (gfA210 m) = 0 := constantCoeff_subtreeGF pat210 (gtA m)

/-- Generating function `B_{m, j}(x)` for the subtree rooted at `b_{m, j} = 0^m j`. -/
noncomputable def gfB210 (m j : ℕ) : PowerSeries ℚ := subtreeGF pat210 (gtB m j)

theorem gfB210_def (m j : ℕ) : gfB210 m j = subtreeGF pat210 (gtB m j) := rfl

@[simp, grind =] theorem constantCoeff_gfB210 (m j : ℕ) :
    PowerSeries.constantCoeff (gfB210 m j) = 0 := constantCoeff_subtreeGF pat210 (gtB m j)

theorem coeff_gfA210_one {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (gfA210 1) = ((invSeqsAvoiding n pat210).card : ℚ) := by
  rw [gfA210, show gtA 1 = [0] by rfl]; exact subtreeGF_zero_root pat210 (gtA_avoids_pat210 1) hn

theorem coeff_gfA210_one_canonical {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (gfA210 1) = ((canonicalInvSeqsAvoiding n pat210).card : ℚ) := by
  rw [coeff_gfA210_one hn, card_canonicalInvSeqsAvoiding]

private lemma sum_Ico_one_eq_Icc {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.Ico 1 (n + 1)).map f).sum = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [← List.sum_toFinset _ (List.Ico.nodup 1 (n + 1))]
  exact Finset.sum_congr
    (by ext j; simp only [List.mem_toFinset, List.Ico.mem, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

/-- Recurrence `A_m(x) = x + x A_{m+1}(x) + x ∑_{j=1}^m B_{m,j}(x)`. -/
theorem eq_a1 (m : ℕ) :
    gfA210 m = PowerSeries.X + PowerSeries.X * gfA210 (m + 1) +
      PowerSeries.X * ∑ j ∈ Finset.Icc 1 m, gfB210 m j := by
  have h := (succession_rule_gtA m).subtreeGF_eq
  simp only [List.map_cons, List.sum_cons, List.map_map] at h
  have hsum : ((List.Ico 1 (m + 1)).map (subtreeGF pat210 ∘ gtB m)).sum =
      ∑ j ∈ Finset.Icc 1 m, gfB210 m j := sum_Ico_one_eq_Icc m (gfB210 m)
  rw [gfA210, h, hsum, mul_add]; change PowerSeries.X + (PowerSeries.X * gfA210 (m + 1) + _) = _
  ring

/-- Recurrence `B_{m,j}(x) = x + j x B_{m+2-j,1}(x) + x B_{m+1,j}(x) +
x ∑_{k=1}^{m+1-j} B_{m+1-j,k}(x)` for `1 ≤ j ≤ m`. -/
theorem eq_a2 {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    gfB210 m j = PowerSeries.X + (j : ℚ) • PowerSeries.X * gfB210 (m + 2 - j) 1 +
      PowerSeries.X * gfB210 (m + 1) j +
      PowerSeries.X * ∑ k ∈ Finset.Icc 1 (m + 1 - j), gfB210 (m + 1 - j) k := by
  have h := (succession_rule_gtB hj hjm).subtreeGF_eq
  simp only [List.map_append, List.map_replicate, List.map_singleton, List.sum_append,
    List.sum_replicate, List.sum_singleton, List.map_map] at h
  have hsum : ((List.Ico 1 (m + 2 - j)).map (subtreeGF pat210 ∘ gtB (m + 1 - j))).sum =
      ∑ k ∈ Finset.Icc 1 (m + 1 - j), gfB210 (m + 1 - j) k := by
    rw [show m + 2 - j = m + 1 - j + 1 by omega]; exact sum_Ico_one_eq_Icc _ (gfB210 (m + 1 - j))
  rw [gfB210, h, hsum, nsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast]
  simp only [← gfB210_def, mul_add]; ring

/-! ### 3. Catalytic series and functional equations `eq_a3`–`eq_a8` -/

/-- Catalytic series `A(v) = ∑_{m ≥ 1} A_m(x) v^{m-1}` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def seriesA210 : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦ gfA210 (m + 1)

theorem seriesA210_def : seriesA210 = PowerSeries.mk fun m ↦ gfA210 (m + 1) := rfl

@[simp, grind =] theorem coeff_seriesA210 (m : ℕ) :
    PowerSeries.coeff m seriesA210 = gfA210 (m + 1) := PowerSeries.coeff_mk m _

@[simp, grind =] theorem constantCoeff_seriesA210 :
    PowerSeries.constantCoeff seriesA210 = gfA210 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_seriesA210]

/-- Catalytic series `B(v, 1) = ∑_{m ≥ 1} (∑_{j=1}^m B_{m,j}(x)) v^{m-1}` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def seriesBOne210 : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦ ∑ j ∈ Finset.Icc 1 (m + 1), gfB210 (m + 1) j

theorem seriesBOne210_def :
    seriesBOne210 = PowerSeries.mk fun m ↦ ∑ j ∈ Finset.Icc 1 (m + 1), gfB210 (m + 1) j := rfl

@[simp, grind =] theorem coeff_seriesBOne210 (m : ℕ) :
    PowerSeries.coeff m seriesBOne210 = ∑ j ∈ Finset.Icc 1 (m + 1), gfB210 (m + 1) j :=
  PowerSeries.coeff_mk m _

/-- Catalytic series `C(v) = ∑_{m ≥ 1} B_{m,1}(x) v^{m-1}` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def seriesC210 : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m ↦ gfB210 (m + 1) 1

theorem seriesC210_def : seriesC210 = PowerSeries.mk fun m ↦ gfB210 (m + 1) 1 := rfl

@[simp, grind =] theorem coeff_seriesC210 (m : ℕ) :
    PowerSeries.coeff m seriesC210 = gfB210 (m + 1) 1 := PowerSeries.coeff_mk m _

@[simp, grind =] theorem constantCoeff_seriesC210 :
    PowerSeries.constantCoeff seriesC210 = gfB210 1 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_seriesC210]

/-- Bivariate catalytic series `B(v, u) = ∑_{m ≥ 1} ∑_{j=1}^m B_{m,j}(x) u^{m-j} v^{m-1}`
represented in `(ℚ⟦x⟧⟦u⟧)⟦v⟧`. -/
noncomputable def seriesB210 : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦ if r ≤ k then gfB210 (k + 1) (k + 1 - r) else 0

theorem seriesB210_def : seriesB210 = PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦
    if r ≤ k then gfB210 (k + 1) (k + 1 - r) else 0 := rfl

@[simp, grind =] theorem coeff_coeff_seriesB210 (k r : ℕ) :
    PowerSeries.coeff r (PowerSeries.coeff k seriesB210) =
      if r ≤ k then gfB210 (k + 1) (k + 1 - r) else 0 := by
  rw [seriesB210, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private lemma coeff_mul_range {R : Type*} [Semiring R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]; rfl

private lemma coeff_one_sub_X_mul {R : Type*} [Ring R] (f : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X) * f) =
      if k = 0 then PowerSeries.coeff 0 f
      else PowerSeries.coeff k f - PowerSeries.coeff (k - 1) f := by
  rw [sub_mul, one_mul, map_sub]; cases k <;> simp [PowerSeries.coeff_succ_X_mul]

private lemma one_sub_X_mul_geom {R : Type*} [Ring R] :
    (1 - PowerSeries.X) * (PowerSeries.mk fun _ ↦ (1 : R)) = 1 :=
  PowerSeries.ext fun k ↦ by rw [coeff_one_sub_X_mul]; cases k <;> simp

/-- Cleared-denominator catalytic equation for `A(v)`:
`v(1 - v) A(v) = x v + x(1 - v)(A(v) - A(0)) + x v(1 - v) B(v, 1)`. -/
theorem eq_a3 :
    PowerSeries.X * (1 - PowerSeries.X) * seriesA210 =
      PowerSeries.C PowerSeries.X * PowerSeries.X +
        PowerSeries.C PowerSeries.X * (1 - PowerSeries.X) *
          (seriesA210 - PowerSeries.C (gfA210 1)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * (1 - PowerSeries.X) * seriesBOne210 := by
  have hun : PowerSeries.X * seriesA210 =
      PowerSeries.C PowerSeries.X * PowerSeries.X * (PowerSeries.mk fun _ ↦ 1) +
        PowerSeries.C PowerSeries.X * (seriesA210 - PowerSeries.C (gfA210 1)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * seriesBOne210 := by
    apply PowerSeries.ext; intro k; cases k with
    | zero => simp
    | succ k =>
      simp only [map_add, PowerSeries.coeff_succ_X_mul, coeff_seriesA210, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_mk, coeff_seriesBOne210, map_sub, PowerSeries.coeff_succ_C,
        sub_zero, eq_a1 (k + 1), mul_one, add_assoc]
  calc PowerSeries.X * (1 - PowerSeries.X) * seriesA210
      = (1 - PowerSeries.X) * (PowerSeries.X * seriesA210) := by ring
    _ = _ := by rw [hun]; linear_combination (PowerSeries.C PowerSeries.X * PowerSeries.X) *
        one_sub_X_mul_geom (R := PowerSeries ℚ)

/-- Cleared-denominator catalytic equation for `C(v)`:
`v(1 - v) C(v) = x v + 2 x(1 - v)(C(v) - C(0)) + x v(1 - v) B(v, 1)`. -/
theorem eq_a5 :
    PowerSeries.X * (1 - PowerSeries.X) * seriesC210 =
      PowerSeries.C PowerSeries.X * PowerSeries.X +
        2 * PowerSeries.C PowerSeries.X * (1 - PowerSeries.X) *
          (seriesC210 - PowerSeries.C (gfB210 1 1)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * (1 - PowerSeries.X) * seriesBOne210 := by
  have hun : PowerSeries.X * seriesC210 =
      PowerSeries.C PowerSeries.X * PowerSeries.X * (PowerSeries.mk fun _ ↦ 1) +
        2 * PowerSeries.C PowerSeries.X * (seriesC210 - PowerSeries.C (gfB210 1 1)) +
        PowerSeries.C PowerSeries.X * PowerSeries.X * seriesBOne210 := by
    apply PowerSeries.ext; intro k; cases k with
    | zero => simp
    | succ k =>
      simp only [map_add, PowerSeries.coeff_succ_X_mul, coeff_seriesC210, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_mk, coeff_seriesBOne210, PowerSeries.coeff_ofNat_mul, map_sub,
        PowerSeries.coeff_succ_C, sub_zero]
      have h2 := eq_a2 (m := k + 1) (j := 1) (by omega) (by omega)
      simp only [Nat.cast_one, one_smul, show k + 1 + 2 - 1 = k + 2 by omega,
        show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega] at h2
      rw [h2]; simp only [mul_one, ← mul_assoc]; ring
  calc PowerSeries.X * (1 - PowerSeries.X) * seriesC210
      = (1 - PowerSeries.X) * (PowerSeries.X * seriesC210) := by ring
    _ = _ := by rw [hun]; linear_combination (PowerSeries.C PowerSeries.X * PowerSeries.X) *
        one_sub_X_mul_geom (R := PowerSeries ℚ)

/-- Cleared-denominator bivariate catalytic equation for `B(v, u)` in `(ℚ⟦x⟧⟦u⟧)⟦v⟧`, where
`V = PowerSeries.X`, `U = PowerSeries.C PowerSeries.X`, and
`x = PowerSeries.C (PowerSeries.C PowerSeries.X)`. -/
theorem eq_a4 :
    let V : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.X
    let U : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.C PowerSeries.X
    let x : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
      PowerSeries.C (PowerSeries.C PowerSeries.X)
    let Cvu :=
      (seriesC210.map (PowerSeries.C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ))).subst
        (U * V)
    let Buv1 :=
      (seriesBOne210.map (PowerSeries.C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ))).subst
        (U * V)
    let Bv0 := seriesB210.map (PowerSeries.C.comp PowerSeries.constantCoeff)
    U * V * (1 - V) ^ 2 * (1 - U * V) * seriesB210 =
      x * U * V * (1 - V) +
        x * (1 - U * V) * (Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1))) +
        x * (1 - V) ^ 2 * (1 - U * V) * (seriesB210 - Bv0) +
        x * U * V * (1 - V) * (1 - U * V) * Buv1 := by
  intro V U x Cvu Buv1 Bv0
  have hsubUV : PowerSeries.HasSubst (U * V) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' <| by simp [U, V]
  have hUV_pow (d : ℕ) : (U * V) ^ d =
      PowerSeries.C (PowerSeries.X ^ d : PowerSeries (PowerSeries ℚ)) * PowerSeries.X ^ d := by
    simp [U, V, mul_pow]
  have hsubst_map (f : PowerSeries (PowerSeries ℚ)) (k : ℕ) :
      PowerSeries.coeff k ((f.map PowerSeries.C).subst (U * V)) =
        PowerSeries.monomial k (PowerSeries.coeff k f) := by
    rw [PowerSeries.coeff_subst' hsubUV, finsum_eq_single _ k]
    · simp only [PowerSeries.coeff_map, hUV_pow, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_self, mul_one, Algebra.smul_def]
      apply PowerSeries.ext; intro r; by_cases h : r = k
      · subst h; simp
      · simp [PowerSeries.coeff_monomial, h]
    · intro d hd; rw [hUV_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd, mul_zero, smul_zero]
  let geomV : PowerSeries (PowerSeries (PowerSeries ℚ)) := PowerSeries.mk fun _ ↦ 1
  let geomV2 : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun i ↦ PowerSeries.C ((i + 1 : ℕ) : PowerSeries ℚ)
  let geomUV : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun k ↦ PowerSeries.monomial k 1
  let triOnes : PowerSeries (PowerSeries (PowerSeries ℚ)) :=
    PowerSeries.mk fun k ↦ PowerSeries.mk fun r ↦ if r ≤ k then 1 else 0
  have hV1 : (1 - V) * geomV = 1 := one_sub_X_mul_geom
  have hV2' : (1 - V) ^ 2 * geomV2 = 1 := by
    have hV2 : (1 - V) * geomV2 = geomV := PowerSeries.ext fun k ↦ by
      rw [coeff_one_sub_X_mul]; cases k <;> simp [geomV, geomV2, add_comm]
    rw [sq, mul_assoc, hV2, hV1]
  have hUV1 : (1 - U * V) * geomUV = 1 := by
    apply PowerSeries.ext; intro k; rw [sub_mul, one_mul, map_sub,
      show U * V * geomUV = PowerSeries.X * (U * geomUV) by simp [U, V]; ring]
    cases k with
    | zero => simp [geomUV]
    | succ k =>
      apply PowerSeries.ext; intro r
      rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      cases r <;> simp [geomUV, PowerSeries.coeff_monomial,
        PowerSeries.coeff_zero_eq_constantCoeff]
  have hgeomV_UV : geomV * geomUV = triOnes := by
    have htri : (1 - V) * triOnes = geomUV := by
      apply PowerSeries.ext; intro k; rw [coeff_one_sub_X_mul]; apply PowerSeries.ext; intro r
      dsimp only [triOnes, geomUV]; cases k with
      | zero => cases r <;> simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
        split_ifs <;> first | (norm_num; done) | omega
    calc geomV * geomUV = ((1 - V) * geomV) * triOnes := by rw [← htri]; ring
      _ = triOnes := by rw [hV1, one_mul]
  have hUmul (f : PowerSeries (PowerSeries (PowerSeries ℚ))) (a b : ℕ) :
      PowerSeries.coeff b (PowerSeries.coeff a (U * V * f)) =
        if a = 0 ∨ b = 0 then 0 else PowerSeries.coeff (b - 1) (PowerSeries.coeff (a - 1) f) := by
    rw [show U * V * f = V * (U * f) by simp [U, V]; ring]; cases a with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        show PowerSeries.constantCoeff V = 0 by simp [V], zero_mul]; simp
    | succ a => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]; cases b <;> simp
  have hC_shift : Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1)) =
      ((seriesC210 - PowerSeries.C (gfB210 1 1)).map
        (PowerSeries.C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ))).subst (U * V) := by
    apply PowerSeries.ext; intro k; rw [map_sub, hsubst_map, hsubst_map]
    cases k <;> simp [PowerSeries.monomial_zero_eq_C_apply]
  have hdiag_mul (w : ℕ → PowerSeries ℚ) (f : PowerSeries (PowerSeries ℚ)) (k r : ℕ) :
      PowerSeries.coeff r (PowerSeries.coeff k
        ((PowerSeries.mk fun i ↦ PowerSeries.C (w i)) * ((f.map PowerSeries.C).subst (U * V)))) =
        if r ≤ k then w (k - r) * PowerSeries.coeff r f else 0 := by
    rw [coeff_mul_range, map_sum]; by_cases hrk : r ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h, Finset.sum_eq_single (k - r)]
      · rw [PowerSeries.coeff_mk, hsubst_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, show k - (k - r) = r by omega]
      · intro i hi hne; rw [Finset.mem_range] at hi
        rw [PowerSeries.coeff_mk, hsubst_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial,
          ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk, Finset.sum_eq_zero]; intro i hi
      rw [Finset.mem_range] at hi
      rw [PowerSeries.coeff_mk, hsubst_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
  have hun : U * V * seriesB210 =
      U * V * (x * (geomV * geomUV)) +
        x * (geomV2 * (Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1)))) +
        x * (seriesB210 - Bv0) + U * V * (x * (geomV * Buv1)) := by
    apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro r
    have hgeomV_def : geomV = PowerSeries.mk fun (_ : ℕ) ↦ PowerSeries.C (1 : PowerSeries ℚ) :=
      PowerSeries.ext fun _ ↦ by simp [geomV]
    have hBv0 (a : ℕ) : PowerSeries.coeff 0 (PowerSeries.coeff a (seriesB210 - Bv0)) = 0 := by
      simp [Bv0]
    rcases k with _ | k
    · have hB0 : PowerSeries.coeff r (PowerSeries.coeff 0 (seriesB210 - Bv0)) = 0 := by
        rcases r with _ | r
        · exact hBv0 0
        · rw [map_sub, map_sub, coeff_coeff_seriesB210]; simp [Bv0]
      simp only [map_add, hUmul, true_or, ↓reduceIte, x, PowerSeries.coeff_C_mul, hB0, mul_zero,
        add_zero, zero_add]; rw [hC_shift, hdiag_mul]; cases r <;> simp
    · rcases r with _ | r
      · have hC0 : PowerSeries.coeff 0 (PowerSeries.coeff (k + 1)
            (geomV2 * (Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1))))) = 0 := by
          rw [hC_shift, hdiag_mul]; simp
        simp only [map_add, hUmul, or_true, ↓reduceIte, x, PowerSeries.coeff_C_mul, hC0, hBv0,
          mul_zero, add_zero]
      · simp only [map_add, hUmul, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
          ↓reduceIte, Nat.add_sub_cancel, coeff_coeff_seriesB210, hgeomV_UV]
        by_cases hrk : r ≤ k
        · have ht1 : PowerSeries.coeff r (PowerSeries.coeff k (x * triOnes)) = PowerSeries.X := by
            simp [x, triOnes, hrk]
          have ht2 : PowerSeries.coeff (r + 1) (PowerSeries.coeff (k + 1)
              (x * (geomV2 * (Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1)))))) =
              ((k + 1 - r : ℕ) : ℚ) • PowerSeries.X * gfB210 (r + 2) 1 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hC_shift, hdiag_mul]
            simp only [show r + 1 ≤ k + 1 by omega, ↓reduceIte, map_sub, coeff_seriesC210,
              PowerSeries.coeff_succ_C, sub_zero, Algebra.smul_def, PowerSeries.algebraMap_eq,
              map_natCast, show k + 1 - (r + 1) = k - r by omega,
              show k + 1 - r = k - r + 1 by omega]; ring
          have ht3 : PowerSeries.coeff (r + 1) (PowerSeries.coeff (k + 1)
              (x * (seriesB210 - Bv0))) = PowerSeries.X * gfB210 (k + 2) (k + 1 - r) := by
            simp [x, Bv0, show r + 1 ≤ k + 1 by omega,
              show k + 1 + 1 - (r + 1) = k + 1 - r by omega]
          have ht4 : PowerSeries.coeff r (PowerSeries.coeff k (x * (geomV * Buv1))) =
              PowerSeries.X * ∑ j ∈ Finset.Icc 1 (r + 1), gfB210 (r + 1) j := by
            dsimp only [x]; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hgeomV_def,
              hdiag_mul]; simp [hrk]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h, ht1, ht2, ht3, ht4]
          have h2 := eq_a2 (m := k + 1) (j := k + 1 - r) (by omega) (by omega)
          rw [show k + 1 + 2 - (k + 1 - r) = r + 2 by omega, show k + 1 + 1 = k + 2 by omega,
            show k + 1 + 1 - (k + 1 - r) = r + 1 by omega] at h2; exact h2
        · have hC2 : PowerSeries.coeff (r + 1) (PowerSeries.coeff (k + 1)
              (x * (geomV2 * (Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1)))))) = 0 := by
            dsimp only [x]
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hC_shift, hdiag_mul,
              ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
          have hB4 : PowerSeries.coeff r (PowerSeries.coeff k (x * (geomV * Buv1))) = 0 := by
            dsimp only [x]; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hgeomV_def,
              hdiag_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hrk, mul_zero]
          rw [hC2, hB4]; simp [x, triOnes, Bv0, hrk, show ¬ r + 1 ≤ k + 1 by omega]
  calc U * V * (1 - V) ^ 2 * (1 - U * V) * seriesB210
      = (1 - V) ^ 2 * (1 - U * V) * (U * V * seriesB210) := by ring
    _ = x * U * V * (1 - V) * (((1 - V) * geomV) * ((1 - U * V) * geomUV)) +
          x * (1 - U * V) * (((1 - V) ^ 2 * geomV2) *
            (Cvu - PowerSeries.C (PowerSeries.C (gfB210 1 1)))) +
          x * (1 - V) ^ 2 * (1 - U * V) * (seriesB210 - Bv0) +
          x * U * V * (1 - V) * (1 - U * V) * (((1 - V) * geomV) * Buv1) := by rw [hun]; ring
    _ = _ := by rw [hV1, hV2', hUV1]; ring

/-- Diagonal difference identity `B_{m+1, j+1}(x) - B_{m, j}(x) = B_{m-j+1, 1}(x) - A_{m-j+1}(x)`
for all `1 ≤ j ≤ m`, proved directly from `eq_a1` and `eq_a2` by induction on degree. -/
theorem gfB210_shift_diff {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    gfB210 (m + 1) (j + 1) - gfB210 m j = gfB210 (m - j + 1) 1 - gfA210 (m - j + 1) := by
  have hrec : ∀ {m j : ℕ}, 1 ≤ j → j ≤ m →
      (gfB210 (m + 1) (j + 1) - gfB210 m j) - (gfB210 (m - j + 1) 1 - gfA210 (m - j + 1)) =
        PowerSeries.X * ((gfB210 (m + 2) (j + 1) - gfB210 (m + 1) j) -
          (gfB210 (m + 1 - j + 1) 1 - gfA210 (m + 1 - j + 1))) := by
    intro m' j' hj' hjm'
    have hL1 := eq_a2 (m := m' + 1) (j := j' + 1) (by omega) (by omega)
    have hL2 := eq_a2 (m := m') (j := j') hj' hjm'
    have hR1 := eq_a2 (m := m' - j' + 1) (j := 1) le_rfl (by omega)
    have hR2 := eq_a1 (m' - j' + 1)
    simp only [show m' + 1 + 2 - (j' + 1) = m' - j' + 2 by omega,
      show m' + 1 + 1 - (j' + 1) = m' + 1 - j' by omega,
      show m' + 2 - j' = m' - j' + 2 by omega, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      show m' - j' + 1 + 2 - 1 = m' - j' + 2 by omega,
      show m' - j' + 1 + 1 - 1 = m' - j' + 1 by omega,
      show m' - j' + 1 + 1 = m' - j' + 2 by omega,
      show m' + 1 - j' + 1 = m' - j' + 2 by omega] at hL1 hL2 hR1 hR2 ⊢
    rw [hL1, hL2, hR1, hR2, show m' - j' + 1 = m' + 1 - j' by omega]; ring
  have hcoeff (n : ℕ) : ∀ m j : ℕ, 1 ≤ j → j ≤ m →
      PowerSeries.coeff n ((gfB210 (m + 1) (j + 1) - gfB210 m j) -
        (gfB210 (m - j + 1) 1 - gfA210 (m - j + 1))) = 0 := by
    induction n with
    | zero => intro m' j' hj' hjm'; rw [hrec hj' hjm']; simp
    | succ n ih =>
      intro m' j' hj' hjm'; rw [hrec hj' hjm', PowerSeries.coeff_succ_X_mul]
      exact ih (m' + 1) j' hj' (by omega)
  exact sub_eq_zero.mp (PowerSeries.ext fun n ↦ hcoeff n m j hj hjm)

/-- Catalytic relation `(1 - v)^2 B(v, 1) = C(v) - v A(v)` proved from `eq_a1` and `eq_a2`. -/
theorem eq_a6 :
    (1 - PowerSeries.X) ^ 2 * seriesBOne210 = seriesC210 - PowerSeries.X * seriesA210 := by
  let S : PowerSeries (PowerSeries ℚ) := PowerSeries.mk fun m ↦
    (∑ r ∈ Finset.Icc 1 (m + 1), gfB210 r 1) - ∑ r ∈ Finset.Icc 1 m, gfA210 r
  have h1 : (1 - PowerSeries.X) * seriesBOne210 = S := by
    apply PowerSeries.ext; intro m; rw [coeff_one_sub_X_mul]; cases m with
    | zero => simp [S]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, coeff_seriesBOne210,
        Nat.add_sub_cancel, S, PowerSeries.coeff_mk]
      have hsplit : ∑ j ∈ Finset.Icc 1 (m + 2), gfB210 (m + 2) j =
          gfB210 (m + 2) 1 + ∑ j ∈ Finset.Icc 1 (m + 1), gfB210 (m + 2) (j + 1) := by
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ m + 2)]; congr 1
        refine Finset.sum_nbij' (· - 1) (· + 1)
          (fun _ h ↦ by rw [Finset.mem_Ioc] at h; rw [Finset.mem_Icc]; omega)
          (fun _ h ↦ by rw [Finset.mem_Icc] at h; rw [Finset.mem_Ioc]; omega)
          (fun _ h ↦ by rw [Finset.mem_Ioc] at h; omega) (fun _ _ ↦ by omega)
          (fun a h ↦ by rw [Finset.mem_Ioc] at h; exact congrArg (gfB210 (m + 2)) (by omega))
      rw [hsplit, add_sub_assoc, ← Finset.sum_sub_distrib]
      have hsub : ∑ j ∈ Finset.Icc 1 (m + 1), (gfB210 (m + 2) (j + 1) - gfB210 (m + 1) j) =
          ∑ r ∈ Finset.Icc 1 (m + 1), (gfB210 r 1 - gfA210 r) :=
        Finset.sum_bij (fun j _ ↦ m + 2 - j)
          (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun _ hj₁ _ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun r hr ↦ ⟨m + 2 - r, by rw [Finset.mem_Icc] at hr ⊢; omega,
            by rw [Finset.mem_Icc] at hr; omega⟩)
          (fun j hj ↦ by
            rw [Finset.mem_Icc] at hj; simpa [show m + 1 - j + 1 = m + 2 - j by omega] using
              gfB210_shift_diff (m := m + 1) (j := j) hj.1 hj.2)
      rw [hsub, Finset.sum_sub_distrib,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2) (fun r ↦ gfB210 r 1),
        show m + 1 + 1 = m + 2 by omega]; ring
  have h2 : (1 - PowerSeries.X) * S = seriesC210 - PowerSeries.X * seriesA210 := by
    apply PowerSeries.ext; intro m; rw [coeff_one_sub_X_mul]; cases m with
    | zero => simp [S]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, S, PowerSeries.coeff_mk,
        Nat.add_sub_cancel, map_sub, coeff_seriesC210, PowerSeries.coeff_succ_X_mul,
        coeff_seriesA210]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2) (fun r ↦ gfB210 r 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun r ↦ gfA210 r),
        show m + 1 + 1 = m + 2 by omega]; ring
  rw [sq, mul_assoc, h1, h2]

/-- Cleared-denominator elimination of `B(v, 1)` yielding `v x C(v)` in terms of `A(v)` and
`A(0)`: `v x C(v) = (v^3 - 2 v^2 + 2 v x + v - x) A(v) + x (1 - v)^2 A(0) + x v (v - 1)`. -/
theorem eq_a7 :
    let V : PowerSeries (PowerSeries ℚ) := PowerSeries.X
    let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
    V * x * seriesC210 = (V ^ 3 - 2 * V ^ 2 + 2 * V * x + V - x) * seriesA210 +
      x * (1 - V) ^ 2 * PowerSeries.C (gfA210 1) + x * V * (V - 1) := by
  intro V x; have h3 := eq_a3; have h6 := eq_a6
  linear_combination -(1 - V) * h3 - (V * x) * h6

/-- Kernel polynomial `K(v) = 2x^2 - 3x(x+1)v + (5x+1)v^2 - 2(x+1)v^3 + v^4` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def kernelPolyV : PowerSeries (PowerSeries ℚ) :=
  let V : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  2 * x ^ 2 - 3 * x * (x + 1) * V + (5 * x + 1) * V ^ 2 - 2 * (x + 1) * V ^ 3 + V ^ 4

theorem kernelPolyV_def : kernelPolyV =
    let V : PowerSeries (PowerSeries ℚ) := PowerSeries.X
    let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
    2 * x ^ 2 - 3 * x * (x + 1) * V + (5 * x + 1) * V ^ 2 - 2 * (x + 1) * V ^ 3 + V ^ 4 := rfl

/-- Right-hand side of the cleared-denominator kernel equation for `A(v)` in `(ℚ⟦x⟧)⟦v⟧`. -/
noncomputable def rhsKernelPolyV : PowerSeries (PowerSeries ℚ) :=
  let V : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  x * (2 * x - (3 * x + 1) * V + 2 * (x + 1) * V ^ 2 - V ^ 3) * PowerSeries.C (gfA210 1) -
    2 * x ^ 2 * V * PowerSeries.C (gfB210 1 1) - x * V * (V - 2 * x) * (V - 1)

theorem rhsKernelPolyV_def : rhsKernelPolyV =
    let V : PowerSeries (PowerSeries ℚ) := PowerSeries.X
    let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
    x * (2 * x - (3 * x + 1) * V + 2 * (x + 1) * V ^ 2 - V ^ 3) * PowerSeries.C (gfA210 1) -
      2 * x ^ 2 * V * PowerSeries.C (gfB210 1 1) - x * V * (V - 2 * x) * (V - 1) := rfl

/-- Cleared-denominator kernel equation `K(v) * A(v) = rhsKernelPolyV` in `(ℚ⟦x⟧)⟦v⟧`. -/
theorem eq_a8 : kernelPolyV * seriesA210 = rhsKernelPolyV := by
  let V : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  let Q : PowerSeries (PowerSeries ℚ) := V * (1 - V) ^ 2 - 2 * x * (1 - V) ^ 2 - x * V
  have h5 : Q * seriesC210 = x * V * (1 - V) - 2 * x * (1 - V) ^ 2 * PowerSeries.C (gfB210 1 1) -
      x * V ^ 2 * seriesA210 := by
    have h5a := eq_a5; have h6 := eq_a6
    linear_combination (1 - V) * h5a + (x * V) * h6
  have h1v2 : (1 - V) ^ 2 * (kernelPolyV * seriesA210 - rhsKernelPolyV) = 0 := by
    have h7 := eq_a7; simp only [kernelPolyV, rhsKernelPolyV]
    linear_combination (V * x) * h5 - Q * h7
  let g : PowerSeries (PowerSeries ℚ) := PowerSeries.mk fun _ ↦ 1
  calc kernelPolyV * seriesA210
      = kernelPolyV * seriesA210 -
          g ^ 2 * ((1 - V) ^ 2 * (kernelPolyV * seriesA210 - rhsKernelPolyV)) := by
        rw [h1v2, mul_zero, sub_zero]
    _ = kernelPolyV * seriesA210 -
          ((1 - V) * g) ^ 2 * (kernelPolyV * seriesA210 - rhsKernelPolyV) := by ring
    _ = rhsKernelPolyV := by rw [one_sub_X_mul_geom, one_pow, one_mul]; ring

end Papers.arxiv_2401_06662
